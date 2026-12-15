-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.complementary_coin_concentration_high
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:44:50.970486+00:00
-- url     : https://prove2.me/submissions/3db16173-6b81-4490-8021-73f5b5db4749

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_ba.hex_f1.Thm_QAlgorithms_Papers_Independent_Intake100_P99_complementary_coin_concentration

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2) (hhigh : 1 / 4 < delta)
    (rho : (n : ℕ) → Matrix (Qubits n) (Qubits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hX : ExponentiallySmall (fun n => coinXFailure (rho n) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => coinZFailure (rho n) delta epsilon) :=
  complementary_coin_concentration delta hdelta rho hstate hX

end
