-- Prove2me | solution 1 for Kyprianou.Ch05.positiveJointTailKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:26.172356+00:00
-- url     : https://prove2.me/submissions/53821529-9a33-43b5-9fd2-5a411115accb

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Express the positive joint tail as a reflected potential integral. -/
theorem solution
    (U Pi : Measure Real) (x a b : Real) (ha : 0 < a) :
    jumpPotentialKernel U Pi x (Ioi a) (Ioi b ∩ Icc 0 x) =
      ∫⁻ v in Icc 0 x, (if b < x-v then Pi (Ioi (a+x-v)) else 0) ∂U := by
  classical
  unfold jumpPotentialKernel
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := U) (measurableSet_Icc : MeasurableSet (Icc (0 : Real) x))] with v hv
  have hmem : x-v ∈ Icc (0 : Real) x :=
    ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
  by_cases hb : b < x-v
  · rw [if_pos hb]
    calc
      _ = ∫⁻ z in Ioi (x-v), (Ioi (a+x-v)).indicator (fun _ => (1 : ENNReal)) z ∂Pi := by
        apply lintegral_congr
        intro z
        have hz : z-(x-v) ∈ Ioi a ↔ z ∈ Ioi (a+x-v) := by
          change a < z-(x-v) ↔ a+x-v < z
          constructor <;> intro h <;> linarith
        simp [hz, hb, hmem, Set.indicator]
      _ = _ := by
        rw [lintegral_indicator measurableSet_Ioi,
          Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by linarith)), setLIntegral_one]
  · simp [hb]
