-- Prove2me | solution 2 for BealCycle14.level_100_and_200_inertia_invariants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:37.244468+00:00
-- url     : https://prove2.me/submissions/63c92b4c-c894-4eed-a193-b98e91e74b02

import Mathlib
import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14
theorem solution :
    -- All 4 curves at M | 100 (valuations AND exact a_3, a_7 traces from Table 1):
    checkCurveValuationsAndTraces 0 1 0 4 4 4 8 0 2 (-2) 2 = true ∧
    checkCurveValuationsAndTraces 1 0 1 (-1) (-2) 0 1 2 4 1 2 = true ∧
    checkCurveValuationsAndTraces 1 1 1 (-3) 1 0 5 1 2 (-1) (-2) = true ∧
    checkCurveValuationsAndTraces 0 (-1) 0 (-33) 62 6 4 2 7 2 (-2) = true ∧
    -- Additional 6 curves at M | 200 (M = 40 and M = 200):
    checkCurveValuationsAndTraces 0 0 0 (-7) (-6) 4 8 0 2 0 (-4) = true ∧
    checkCurveValuationsAndTraces 0 0 0 125 (-1250) 4 11 3 8 (-3) 2 = true ∧
    checkCurveValuationsAndTraces 0 0 0 (-50) 125 5 4 2 7 0 4 = true ∧
    checkCurveValuationsAndTraces 0 0 0 5 (-10) 4 11 1 2 3 (-2) = true ∧
    -- Unique two e_5 = 4 curves at M | 200: 200b1 (v5(D) = 3, III) and 200d1 (v5(D) = 9, III*):
    checkCurveValuationsAndTraces 0 1 0 (-3) (-2) 5 4 1 3 (-2) (-2) = true ∧
    checkCurveValuationsAndTraces 0 (-1) 0 (-83) (-88) 5 4 3 9 2 2 = true ∧
    -- Exact tame defect formulas 12 / gcd(12, v5(D)):
    12 / Nat.gcd 12 4 = 3 ∧ 12 / Nat.gcd 12 2 = 6 ∧ 12 / Nat.gcd 12 8 = 3 ∧
    12 / Nat.gcd 12 3 = 4 ∧ 12 / Nat.gcd 12 9 = 4 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
