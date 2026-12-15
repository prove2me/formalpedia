-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:30:41.974997+00:00
-- url     : https://prove2.me/submissions/e0c7db5f-236f-4266-9d31-f89ce538dc50
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_1b.hex_91.Thm_QAlgorithms_Papers_Independent_Intake100_P99_balanced_attack_phase_bit_gap_low
import Theorems.hex_74.hex_41.Thm_QAlgorithms_Papers_Independent_Intake100_P99_balanced_attack_phase_bit_gap_high

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99
open QAlgorithms.Papers.Independent.Information100.P69 (diamond)
open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2)
    (rho : (n : ℕ) → Matrix (PairCoinBits n) (PairCoinBits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hbalanced : ExponentiallySmall
      (fun n => coinXFailure (traceLeft (rho n)) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => phaseBitGapFailure (rho n) delta epsilon) := by
  by_cases hlow : delta ≤ 1 / 4
  · exact QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap_low
      delta hdelta hlow rho hstate hbalanced
  · have hhigh : 1 / 4 < delta := lt_of_not_ge hlow
    exact QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap_high
      delta hdelta hhigh rho hstate hbalanced

end
