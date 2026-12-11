-- Prove2me | solution 1 for SnarkGen.EdgeInsertion.twoColourFactor_isEvenTwoFactor
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T16:00:48.370199+00:00
-- url     : https://prove2.me/submissions/ff15b03d-0a04-4dbf-a24e-4cb65da4a61c

import Mathlib
import Definitions.hex_81.hex_35.Def_SnarkGen_EdgeInsertion_EvenTwoFactor
import Definitions.hex_5c.hex_4b.Def_SnarkGen_EdgeInsertion_twoColourFactor

open SnarkGen.EdgeInsertion

namespace SnarkTFAux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- colour of the edge `vw` seen from `v` -/
def col (C : G.lineGraph.Coloring (Fin 3)) (v : V) (w : G.neighborSet v) : Fin 3 :=
  C ⟨s(v, w.1), w.2⟩

lemma col_inj (C : G.lineGraph.Coloring (Fin 3)) (v : V) : Function.Injective (col C v) := by
  intro w₁ w₂ h
  by_contra hne
  apply C.valid _ h
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  refine ⟨fun h' => hne ?_, v, by simp, by simp⟩
  have : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val h'
  simp at this
  rcases this with h1 | ⟨h1, h2⟩
  · exact Subtype.ext h1
  · have := w₁.2
    rw [SimpleGraph.mem_neighborSet, h2] at this
    exact absurd this (G.loopless.irrefl v)

lemma col_bij (hG : G.IsRegularOfDegree 3) (C : G.lineGraph.Coloring (Fin 3)) (v : V) :
    Function.Bijective (col C v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨col_inj C v, ?_⟩
  rw [SimpleGraph.card_neighborSet_eq_degree, hG v]; rfl

lemma tcf_adj (C : G.lineGraph.Coloring (Fin 3)) (i j : Fin 3) (v w : V) :
    (twoColourFactor C i j).Adj v w ↔
      ∃ h : G.Adj v w, C ⟨s(v, w), h⟩ = i ∨ C ⟨s(v, w), h⟩ = j := by
  simp only [twoColourFactor, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h, hc⟩, -⟩; exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩; exact ⟨⟨h, hc⟩, G.ne_of_adj h⟩

lemma exists_unique_col (hG : G.IsRegularOfDegree 3) (C : G.lineGraph.Coloring (Fin 3))
    (v : V) (k : Fin 3) : ∃! w : V, ∃ h : G.Adj v w, C ⟨s(v, w), h⟩ = k := by
  obtain ⟨w, hw⟩ := (col_bij hG C v).2 k
  refine ⟨w.1, ⟨w.2, hw⟩, ?_⟩
  rintro u ⟨hu, hcu⟩
  have := (col_inj C v) (a₁ := ⟨u, hu⟩) (a₂ := w) (by rw [hw]; exact hcu)
  exact congrArg Subtype.val this

lemma card_pair (i j : Fin 3) (h : i ≠ j) : Fintype.card {k : Fin 3 // k = i ∨ k = j} = 2 := by
  revert i j; decide

end SnarkTFAux

open SnarkTFAux

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (C : G.lineGraph.Coloring (Fin 3)) (i j : Fin 3) (hij : i ≠ j) :
    IsEvenTwoFactor G (twoColourFactor C i j) := by
  classical
  set F := twoColourFactor C i j with hF
  have hle : F ≤ G := fun v w h => ((tcf_adj C i j v w).1 h).1
  refine ⟨⟨hle, fun v => ?_⟩, fun c => ?_⟩
  · -- degree 2
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    let e := Equiv.ofBijective _ (col_bij hG C v)
    have h1 : F.neighborSet v ≃ {x : G.neighborSet v // e x = i ∨ e x = j} :=
      { toFun := fun w => ⟨⟨w.1, ((tcf_adj C i j v w.1).1 w.2).1⟩,
          ((tcf_adj C i j v w.1).1 w.2).2⟩
        invFun := fun x => ⟨x.1.1, (tcf_adj C i j v x.1.1).2 ⟨x.1.2, x.2⟩⟩
        left_inv := fun w => rfl
        right_inv := fun x => rfl }
    have h2 : {x : G.neighborSet v // e x = i ∨ e x = j} ≃ {k : Fin 3 // k = i ∨ k = j} :=
      e.subtypeEquiv (fun x => Iff.rfl)
    rw [Fintype.card_congr (h1.trans h2)]
    exact card_pair i j hij
  · -- even components via the perfect matching of colour i
    let M : F.Subgraph :=
      { verts := Set.univ
        Adj := fun v w => ∃ h : G.Adj v w, C ⟨s(v, w), h⟩ = i
        adj_sub := fun {v w} ⟨h, hc⟩ => (tcf_adj C i j v w).2 ⟨h, Or.inl hc⟩
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun v w ⟨h, hc⟩ => ⟨h.symm, by
          have : (⟨s(w, v), h.symm⟩ : G.edgeSet) = ⟨s(v, w), h⟩ := Subtype.ext Sym2.eq_swap
          rw [this]; exact hc⟩⟩ }
    have hM : M.IsPerfectMatching := by
      refine ⟨fun v _ => exists_unique_col hG C v i, fun v => Set.mem_univ v⟩
    have := c.even_card_of_isPerfectMatching hM
    rw [Nat.card_eq_fintype_card]
    convert this
