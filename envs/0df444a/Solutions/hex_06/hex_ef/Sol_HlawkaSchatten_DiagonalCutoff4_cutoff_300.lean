-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_300
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T14:45:48.979578+00:00
-- url     : https://prove2.me/submissions/b3cd79dd-0e94-4807-815f-01e1046446aa

import Theorems.hex_f1.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_310
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_71.hex_9d.Thm_Hlawka290_real_three_300_to_310

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution : ∀ p : ℝ, 3 ≤ p →
    IsLeast {C : ℝ | ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  rcases le_or_gt p (31/10 : ℝ) with upper | lower
  · exact HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p
      (by linarith only [hp]) (Hlawka290.real_three_300_to_310 p hp upper)
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_310 p lower.le

#print axioms solution
