-- Prove2me | solution 1 for NullConeExactAxialAudit.no_nonempty_finite_weyl_pair
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T20:12:33.243751+00:00
-- url     : https://prove2.me/submissions/79cccba5-38e3-4997-aa3a-7af51726df89

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace NullConeAxialMomentumClock
theorem finite_weyl_phase {n : ℕ} {ω : ℂ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) (h : U*V = ω • (V*U)) :
    ω^n = 1 := by
  have heq := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at heq
  apply mul_right_cancel₀ (mul_ne_zero hv hu)
  rw [← heq,one_mul,mul_comm]

end NullConeAxialMomentumClock


theorem solution {n : ℕ} {phase : ℂ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) (not_root : ∀ m : ℕ, 0 < m → phase ^ m ≠ 1)
    (invertibleU : U.det ≠ 0) (invertibleV : V.det ≠ 0)
    (relation : U * V = phase • (V * U)) : False := by
  exact not_root n hn (NullConeAxialMomentumClock.finite_weyl_phase invertibleU invertibleV relation)
