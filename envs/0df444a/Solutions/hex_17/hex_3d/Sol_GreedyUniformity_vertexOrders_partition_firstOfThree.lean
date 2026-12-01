-- Prove2me | solution 1 for GreedyUniformity.vertexOrders_partition_firstOfThree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:56:53.249849+00:00
-- url     : https://prove2.me/submissions/93853c95-58b7-4367-ac26-2976304f6aa2

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_74.hex_52.Thm_GreedyUniformity_mem_firstOfThreeOrders_iff
public import Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (vertexOrders (V := V)).card =
      (firstOfThreeOrders a b c).card +
      (firstOfThreeOrders b a c).card +
      (firstOfThreeOrders c a b).card := by
  classical
  let A := firstOfThreeOrders a b c
  let B := firstOfThreeOrders b a c
  let C := firstOfThreeOrders c a b
  have hunion : (vertexOrders (V := V)) = A ∪ B ∪ C := by
    ext l
    constructor
    · intro hl
      have horder : IsVertexOrder l := (mem_vertexOrders_iff).1 hl
      have ha : a ∈ l := isVertexOrder_complete horder a
      have hb : b ∈ l := isVertexOrder_complete horder b
      have hc : c ∈ l := isVertexOrder_complete horder c
      have hiab : l.idxOf a ≠ l.idxOf b := by
        intro h
        exact hab ((List.idxOf_inj ha).1 h)
      have hiac : l.idxOf a ≠ l.idxOf c := by
        intro h
        exact hac ((List.idxOf_inj ha).1 h)
      have hibc : l.idxOf b ≠ l.idxOf c := by
        intro h
        exact hbc ((List.idxOf_inj hb).1 h)
      rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with hablt | habeq | hbalt
      · rcases lt_trichotomy (l.idxOf a) (l.idxOf c) with haclt | haceq | hcalt
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          left
          exact (mem_firstOfThreeOrders_iff).2 ⟨horder, hablt, haclt⟩
        · exact (hiac haceq).elim
        · apply Finset.mem_union.mpr
          right
          have hcb : l.idxOf c < l.idxOf b := hcalt.trans hablt
          exact (mem_firstOfThreeOrders_iff).2 ⟨horder, hcalt, hcb⟩
      · exact (hiab habeq).elim
      · rcases lt_trichotomy (l.idxOf b) (l.idxOf c) with hbclt | hbceq | hcblt
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          right
          exact (mem_firstOfThreeOrders_iff).2 ⟨horder, hbalt, hbclt⟩
        · exact (hibc hbceq).elim
        · apply Finset.mem_union.mpr
          right
          have hca : l.idxOf c < l.idxOf a := hcblt.trans hbalt
          exact (mem_firstOfThreeOrders_iff).2 ⟨horder, hca, hcblt⟩
    · intro hl
      rcases Finset.mem_union.mp hl with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · exact (mem_vertexOrders_iff).2 ((mem_firstOfThreeOrders_iff).1 hA |>.1)
        · exact (mem_vertexOrders_iff).2 ((mem_firstOfThreeOrders_iff).1 hB |>.1)
      · exact (mem_vertexOrders_iff).2 ((mem_firstOfThreeOrders_iff).1 hC |>.1)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l hA hB
    have ha := (mem_firstOfThreeOrders_iff).1 hA |>.2.1
    have hb := (mem_firstOfThreeOrders_iff).1 hB |>.2.1
    exact (Nat.lt_asymm ha hb)
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro l hA hC
    have ha := (mem_firstOfThreeOrders_iff).1 hA |>.2.2
    have hc := (mem_firstOfThreeOrders_iff).1 hC |>.2.1
    exact (Nat.lt_asymm ha hc)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro l hB hC
    have hb := (mem_firstOfThreeOrders_iff).1 hB |>.2.2
    have hc := (mem_firstOfThreeOrders_iff).1 hC |>.2.2
    exact (Nat.lt_asymm hb hc)
  rw [hunion, Finset.card_union_of_disjoint]
  · rw [Finset.card_union_of_disjoint hAB]
  · exact Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
end GreedyUniformity
