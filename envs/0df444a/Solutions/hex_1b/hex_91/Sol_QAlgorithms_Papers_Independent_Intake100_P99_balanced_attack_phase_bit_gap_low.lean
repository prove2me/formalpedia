-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap_low
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:39:02.637005+00:00
-- url     : https://prove2.me/submissions/44ba8216-2a8a-432d-bb77-9bc267e7a2dc

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_0a.hex_21.Thm_QAlgorithms_Papers_Independent_Intake100_P99_balanced_attack_phase_bit_gap

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2) (hlow : delta ≤ 1 / 4)
    (rho : (n : ℕ) → Matrix (PairCoinBits n) (PairCoinBits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hbalanced : ExponentiallySmall
      (fun n => coinXFailure (traceLeft (rho n)) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => phaseBitGapFailure (rho n) delta epsilon) :=
  balanced_attack_phase_bit_gap delta hdelta rho hstate hbalanced

end
