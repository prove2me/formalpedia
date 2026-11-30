-- Prove2me | solution 1 for SpecialRelativity.mass_energy
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:55:14.68426+00:00
-- url     : https://prove2.me/submissions/8ace42b8-ad9f-4359-ad4b-e498a3756457

import Definitions.hex_b6.hex_24.Def_SpecialRelativity

open SpecialRelativity

theorem solution (m : ℝ) (hm : 0 ≤ m) (v : Sp) (hv0 : v 0 = 1)
    (hsp : spatialSpeed v < 1) :
    mink (fourMomentum m v) (fourMomentum m v) = -(m * m) := by
  let σ := (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hs₀ : 0 ≤ spatialSpeed v := Real.sqrt_nonneg _
  have hs₂ : (spatialSpeed v) ^ 2 = σ := Real.sq_sqrt hσ
  have hd : 0 < 1 - σ := by nlinarith [mul_pos (sub_pos.mpr hsp) (by linarith : 0 < 1 + spatialSpeed v)]
  have hγ : (gammaFactor (spatialSpeed v)) ^ 2 * (1 - σ) = 1 := by
    rw [gammaFactor, hs₂, div_pow, one_pow, Real.sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne']
  have h₂ : (2 : Fin 4) ≠ 0 := by decide
  have h₃ : (3 : Fin 4) ≠ 0 := by decide
  calc
    _ = -(m * m) * ((gammaFactor (spatialSpeed v)) ^ 2 * (1 - σ)) := by
      norm_num [mink, fourMomentum, σ, h₂, h₃]
      ring
    _ = _ := by rw [hγ, mul_one]
