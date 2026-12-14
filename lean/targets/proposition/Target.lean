import Mathlib

open SimpleGraph
open scoped Sym2

def chordSet : Finset (Sym2 (Fin 12)) :=
  {s((0 : Fin 12),2),s((3 : Fin 12),5),s((6 : Fin 12),8),s((9 : Fin 12),11)}

def recordedGraph : SimpleGraph (Fin 12) :=
  cycleGraph 12 ⊔ SimpleGraph.fromEdgeSet (chordSet : Set (Sym2 (Fin 12)))

def erasedGraph (x : Fin 12) : SimpleGraph {v : Fin 12 // v ≠ x} :=
  recordedGraph.induce {v | v ≠ x}

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

def wishpool_target_prop : Prop :=
  recordedGraph.Connected ∧
    {x : Fin 12 | (erasedGraph x).Connected ∧
      doubledWiener (erasedGraph x) = doubledWiener recordedGraph}.ncard = 8
