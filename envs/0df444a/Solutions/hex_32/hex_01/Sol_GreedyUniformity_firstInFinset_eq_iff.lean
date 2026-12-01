-- Prove2me | solution 1 for GreedyUniformity.firstInFinset_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:01.824498+00:00
-- url     : https://prove2.me/submissions/9f911b09-805f-46d6-8d9e-a3b0ec18b0e4

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Theorems.hex_7e.hex_f1.Thm_GreedyUniformity_firstInFinset_mem
public import Theorems.hex_c4.hex_e0.Thm_GreedyUniformity_precedes_or_precedes_of_isVertexOrder_firstIn
public import Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_3d.hex_3c.Thm_GreedyUniformity_precedes_idxOf_lt
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (R : Finset V) (hR : R.Nonempty)
    {order : List V} (horder : IsVertexOrder order) (a : V) :
    firstInFinset R hR order = a ↔
      a ∈ R ∧ ∀ b ∈ R, b ≠ a → Precedes order a b := by
  constructor
  · intro hfirst
    have ha : a ∈ R := by
      rw [← hfirst]
      exact firstInFinset_mem R hR order
    refine ⟨ha, ?_⟩
    intro b hb hba
    rcases precedes_or_precedes_of_isVertexOrder_firstIn horder (Ne.symm hba) with
      hab | hbaPrec
    · exact hab
    · have hlt :=
        precedes_idxOf_lt (isVertexOrder_nodup horder) hbaPrec
      have hle :
          order.idxOf (firstInFinset R hR order) ≤ order.idxOf b := by
        unfold firstInFinset
        exact Function.argminOn_le
          (fun x : V => order.idxOf x) (↑R : Set V) hb
      rw [hfirst] at hle
      omega
  · rintro ⟨ha, hprec⟩
    let m := firstInFinset R hR order
    have hm : m ∈ R := firstInFinset_mem R hR order
    by_contra hma
    have ham : Precedes order a m := hprec m hm hma
    have hlt := precedes_idxOf_lt (isVertexOrder_nodup horder) ham
    have hle : order.idxOf m ≤ order.idxOf a := by
      dsimp [m]
      unfold firstInFinset
      exact Function.argminOn_le
        (fun x : V => order.idxOf x) (↑R : Set V) ha
    omega
end GreedyUniformity
