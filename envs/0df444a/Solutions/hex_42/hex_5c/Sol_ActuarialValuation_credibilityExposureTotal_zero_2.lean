-- Prove2me | solution 2 for ActuarialValuation.credibilityExposureTotal_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:01.272864+00:00
-- url     : https://prove2.me/submissions/f33f0335-026f-42b7-b51a-eda5b3b5224b

import Mathlib
import Definitions.hex_34.hex_41.Def_actuarial_credibilityExposureTotal
open ActuarialValuation
theorem solution (p : ℕ → ℝ) :
  credibilityExposureTotal p 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold credibilityExposureTotal; first | rfl | simp_all | ring | omega | grind | aesop)
