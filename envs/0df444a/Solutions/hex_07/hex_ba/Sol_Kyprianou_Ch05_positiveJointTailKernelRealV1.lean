-- Prove2me | solution 1 for Kyprianou.Ch05.positiveJointTailKernelRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:25:07.011504+00:00
-- url     : https://prove2.me/submissions/8657bd0b-aebf-43d2-9164-1d3ac48243ab

import Theorems.hex_3b.hex_f4.Thm_Kyprianou_Ch05_positiveJointTailKernelV1
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Real integral representation of the positive joint-tail kernel. -/
theorem solution
    (U Pi : Measure Real) (x a b : Real) (ha : 0 < a) (hb : 0 ≤ b)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤) :
    (jumpPotentialKernel U Pi x (Ioi a) (Ioi b ∩ Icc 0 x)).toReal =
      ∫ v in Icc 0 x, (if b < x-v then (Pi (Ioi (a+x-v))).toReal else 0) ∂U := by
  rw [positiveJointTailKernelV1 U Pi x a b ha]
  let F : Real → ENNReal := fun v => Pi (Ioi (a+x-v))
  have hF : Monotone F := by
    intro s t hst
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  have hm : Measurable (fun v : Real => if b < x-v then F v else 0) :=
    Measurable.ite
      (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      hF.measurable measurable_const
  have hf : ∀ᵐ v ∂(U.restrict (Icc 0 x)),
      (if b < x-v then F v else 0) < ⊤ := by
    filter_upwards [] with v
    split
    · exact lt_top_iff_ne_top.mpr (hfin _ (by linarith))
    · simp
  calc
    _ = ∫ v in Icc 0 x, (if b < x-v then F v else 0).toReal ∂U :=
      (integral_toReal hm.aemeasurable hf).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with v
      by_cases hv : b < x-v <;> simp [hv,F]
