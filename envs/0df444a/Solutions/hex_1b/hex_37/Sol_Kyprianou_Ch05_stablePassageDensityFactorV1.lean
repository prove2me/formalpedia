-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageDensityFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:37:09.47608+00:00
-- url     : https://prove2.me/submissions/1c99d0ad-35cd-49a8-b331-cdd0132b3de4

import Theorems.hex_b3.hex_fc.Thm_Kyprianou_Ch05_stableGammaNormalizationV1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (alpha x u y : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (hy : y ≤ x) :
    ENNReal.ofReal ((x-y) ^ (alpha-1) / Real.Gamma alpha) *
      ENNReal.ofReal ((u+y) ^ (-1-alpha) / (-Real.Gamma (-alpha))) =
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by
  have hga := Real.Gamma_pos_of_pos ha
  have hn := Kyprianou.Ch05.stableGammaNormalizationV1 alpha ha hb
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy) _) hga.le)]
  congr 1
  rw [← hn, add_comm u y]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
