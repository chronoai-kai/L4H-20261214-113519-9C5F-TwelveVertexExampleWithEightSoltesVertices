import Target
import SoltesTwelveCertificate

open SimpleGraph

private theorem soltesDistance {V : Type} (G : SimpleGraph V) (D : V → V → ℕ)
    (zero : ∀ u v, D u v = 0 ↔ u = v)
    (step : ∀ u v z, G.Adj u v → D u z ≤ D v z + 1)
    (next : ∀ u z, u ≠ z → ∃ v, G.Adj u v ∧ D u z = D v z + 1) :
    G.Preconnected ∧ ∀ u z, G.dist u z = D u z := by
  have walkOfDistance (u z : V) : ∃ w : G.Walk u z, w.length = D u z := by
    have aux (n : ℕ) : ∀ a, D a z = n → ∃ w : G.Walk a z, w.length = n := by
      induction n with
      | zero =>
        intro a h
        obtain rfl := (zero a z).mp h
        exact ⟨Walk.nil, rfl⟩
      | succ n ih =>
        intro a h
        have different : a ≠ z := by
          intro e
          have hz := (zero a z).mpr e
          omega
        obtain ⟨b, hab, decrease⟩ := next a z different
        obtain ⟨w, length⟩ := ih b (by omega)
        exact ⟨Walk.cons hab w, by simp [length]⟩
    exact aux (D u z) u rfl
  have lower {u z : V} (w : G.Walk u z) : D u z ≤ w.length := by
    induction w with
    | nil => simpa using (zero _ _).mpr rfl
    | @cons a b c adj tail ih =>
      have edge := step a b c adj
      simp only [Walk.length_cons]
      omega
  have connected : G.Preconnected := fun u v =>
    ⟨(walkOfDistance u v).choose⟩
  refine ⟨connected, fun u z => le_antisymm ?_ ?_⟩
  · obtain ⟨w, hlen⟩ := walkOfDistance u z
    rw [← hlen]
    exact G.dist_le w
  · obtain ⟨w, hlen⟩ := (connected u z).exists_walk_length_eq_dist
    exact hlen ▸ lower w

open scoped Sym2

private def twelveDistance (m u z : ℕ) : ℕ :=
  SoltesTwelve.entry m u z / 12

private def erasedNext (x u z : Fin 12) : Fin 12 :=
  Fin.ofNat 12 (SoltesTwelve.entry (x.val + 1) u.val z.val % 12)

private def cycleDistance (u z : Fin 12) : ℕ :=
  twelveDistance 0 u.val z.val

private def erasedDistance (x : Fin 12) (u z : {v : Fin 12 // v ≠ x}) : ℕ :=
  twelveDistance (x.val + 1) u.val.val z.val.val

private def twelveAdjacent (u v : Fin 12) : Prop :=
  (cycleGraph 12).Adj u v ∨ (s(u, v) ∈ chordSet ∧ u ≠ v)

private instance (u v : Fin 12) : Decidable (twelveAdjacent u v) := by
  unfold twelveAdjacent
  infer_instance

private theorem twelveAdjacentIff (u v : Fin 12) :
    recordedGraph.Adj u v ↔ twelveAdjacent u v := by
  rw [recordedGraph, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  rfl

private theorem twelveCertificate :
    recordedGraph.Preconnected ∧ ∀ u z, recordedGraph.dist u z = cycleDistance u z := by
  apply soltesDistance
  · decide
  · intro u v z h
    exact (by decide : ∀ u v z, twelveAdjacent u v →
       cycleDistance u z ≤ cycleDistance v z + 1) u v z ((twelveAdjacentIff u v).mp h)
  · intro u z h
    obtain ⟨v, adj, length⟩ :=
      (by decide : ∀ u z, u ≠ z → ∃ v, twelveAdjacent u v ∧
        cycleDistance u z = cycleDistance v z + 1) u z h
    exact ⟨v, (twelveAdjacentIff u v).mpr adj, length⟩

private theorem erasedCertificate (x : Fin 12) :
    (erasedGraph x).Preconnected ∧
      ∀ u z, (erasedGraph x).dist u z = erasedDistance x u z := by
  apply soltesDistance
  · exact (by decide : ∀ (x : Fin 12) u v, erasedDistance x u v = 0 ↔ u = v) x
  · intro u v z h
    exact (by decide : ∀ (x : Fin 12) (u v z : {v : Fin 12 // v ≠ x}),
      twelveAdjacent u.val v.val → erasedDistance x u z ≤ erasedDistance x v z + 1)
      x u v z ((twelveAdjacentIff u.val v.val).mp h)
  · intro u z h
    have rule (x a b : Fin 12) : a ≠ x → b ≠ x → a ≠ b →
        erasedNext x a b ≠ x ∧ twelveAdjacent a (erasedNext x a b) ∧
        twelveDistance (x.val + 1) a.val b.val =
          twelveDistance (x.val + 1) (erasedNext x a b).val b.val + 1 :=
      (by decide : ∀ x a b : Fin 12, a ≠ x → b ≠ x → a ≠ b →
        erasedNext x a b ≠ x ∧ twelveAdjacent a (erasedNext x a b) ∧
        twelveDistance (x.val + 1) a.val b.val =
          twelveDistance (x.val + 1) (erasedNext x a b).val b.val + 1) x a b
    have diff : u.val ≠ z.val := fun eq => h (Subtype.ext eq)
    obtain ⟨outside, adj, length⟩ := rule x u.val z.val u.property z.property diff
    exact ⟨⟨erasedNext x u.val z.val, outside⟩, (twelveAdjacentIff _ _).mpr adj, length⟩

private theorem erasedConnected (x : Fin 12) : (erasedGraph x).Connected := by
  have witness : Nonempty {v : Fin 12 // v ≠ x} := ⟨⟨x + 1, by simp⟩⟩
  exact { preconnected := (erasedCertificate x).1, nonempty := witness }

private def preservingVertices : Finset (Fin 12) := {0, 2, 3, 5, 6, 8, 9, 11}

theorem wishpool_solution : wishpool_target_prop := by
  change recordedGraph.Connected ∧ _
  refine ⟨{ preconnected := twelveCertificate.1 }, ?_⟩
  have preserving :
      {x : Fin 12 | (erasedGraph x).Connected ∧
        doubledWiener (erasedGraph x) = doubledWiener recordedGraph} =
      (preservingVertices : Set (Fin 12)) := by
    ext x
    rw [Set.mem_ofPred_eq, SetLike.mem_coe]
    simp only [erasedConnected, true_and, doubledWiener,
      (erasedCertificate x).2, twelveCertificate.2]
    exact (by decide : ∀ x : Fin 12,
      ((∑ u, ∑ z, erasedDistance x u z) = ∑ u, ∑ z, cycleDistance u z) ↔
      x ∈ preservingVertices) x
  rw [preserving, Set.ncard_coe_finset]
  decide
