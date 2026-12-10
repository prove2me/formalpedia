-- Prove2me | solution 1 for Mata2024.Bridges.bandDensityWeightedIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:38:05.12776+00:00
-- url     : https://prove2.me/submissions/1bb8de22-7831-4097-93fe-401dda2b167b

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (b : ℝ) (k f : ℝ→ℝ) (hm : Measurable k)
    (hn : ∀ y∈Ioo 0 b,0≤k y) :
    (∫ y,f y ∂((volume.restrict (Ioo (0:ℝ) b)).withDensity (fun y => ENNReal.ofReal (k y)))) =
      ∫ y in Ioo (0:ℝ) b,k y*f y := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [ENNReal.toReal_ofReal (hn y hy),smul_eq_mul]
