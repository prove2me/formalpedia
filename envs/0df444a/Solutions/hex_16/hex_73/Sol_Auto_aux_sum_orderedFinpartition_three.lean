-- Prove2me | solution 1 for Auto.aux_sum_orderedFinpartition_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:11:28.868879+00:00
-- url     : https://prove2.me/submissions/442a2ab9-e2aa-4b08-ab16-c28487f39d86

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c3.hex_4d.Thm_Auto_aux_faaAtomicOne_extendLeft_sum_middle
public import Theorems.hex_6b.hex_35.Thm_Auto_aux_faaAtomicOne_sum_branches

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (F : OrderedFinpartition 3 → ℝ) :
    (∑ c : OrderedFinpartition 3, F c) =
      F (OrderedFinpartition.atomic 1).extendLeft.extendLeft +
        F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (0 : Fin 2)) +
          F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (1 : Fin 2)) +
            F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft) +
              F (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendMiddle
                aux_faaAtomicOneMiddleIndex) := by
  simp only [← (OrderedFinpartition.extendEquiv 1).sum_comp,
    ← (OrderedFinpartition.extendEquiv 2).sum_comp, Fintype.sum_sigma,
    Fintype.sum_option, Nat.reduceAdd, OrderedFinpartition.extendEquiv_apply,
    OrderedFinpartition.extend_none, OrderedFinpartition.extend_some,
    OrderedFinpartition.default_eq, Fintype.sum_unique]
  have sum_middle_congr {c d : OrderedFinpartition 2} (h : c = d) :
      (∑ x : Fin c.length, F (c.extendMiddle x)) =
        ∑ x : Fin d.length, F (d.extendMiddle x) := by
    subst d
    rfl
  have hnone :
      (OrderedFinpartition.extendEquiv 1)
        ⟨OrderedFinpartition.atomic 1, none⟩ =
      (OrderedFinpartition.atomic 1).extendLeft := by
    rw [OrderedFinpartition.extendEquiv_apply,
      OrderedFinpartition.extend_none]
  rw [sum_middle_congr hnone]
  have hsome (x : Fin (OrderedFinpartition.atomic 1).length) :
      (OrderedFinpartition.extendEquiv 1)
        ⟨OrderedFinpartition.atomic 1, some x⟩ =
      (OrderedFinpartition.atomic 1).extendMiddle x := by
    rw [OrderedFinpartition.extendEquiv_apply,
      OrderedFinpartition.extend_some]
  have hright (x : Fin (OrderedFinpartition.atomic 1).length) :
      (∑ x_1 : Fin
          ((OrderedFinpartition.extendEquiv 1)
            ⟨OrderedFinpartition.atomic 1, some x⟩).length,
        F (((OrderedFinpartition.extendEquiv 1)
          ⟨OrderedFinpartition.atomic 1, some x⟩).extendMiddle x_1)) =
        ∑ x_1 : Fin ((OrderedFinpartition.atomic 1).extendMiddle x).length,
          F (((OrderedFinpartition.atomic 1).extendMiddle x).extendMiddle x_1) :=
    sum_middle_congr (hsome x)
  simp_rw [hright]
  rw [aux_faaAtomicOne_extendLeft_sum_middle F, aux_faaAtomicOne_sum_branches F]
  ring
end Auto
