-- Prove2me | Definitions.hex_ac.hex_53.Def_MTightCornerTilts
-- name    : MTightCornerTilts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:50:28.044854+00:00
-- url     : https://prove2.me/theorems/ac531cd0-d55e-5b7f-82f6-dfbf6be75bbb
-- title:
--   Matroid prophet module Submission.TightCorner.Tilts
-- statement:
--   Module `Submission.TightCorner.Tilts` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/Tilts.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_58.hex_b8.Def_MTightCornerLogInterval

namespace TightCorner

private theorem p_pos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by decide +kernel)
private theorem p_lt_one : (p : ℝ) < 1 := by exact_mod_cast (show p < 1 by decide +kernel)
private theorem v_pos : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by decide +kernel)
private theorem rho_pos : 0 < (rho : ℝ) := by exact_mod_cast (show 0 < rho by decide +kernel)
private theorem u_pos : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by decide +kernel)
private theorem w_pos : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by decide +kernel)

private theorem eighth_pow {x s : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 8 * s = n) :
    (x ^ s) ^ (8 : ℕ) = x ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Nat.cast_ofNat, hn, Real.rpow_natCast]

/-- The `p^(-1/4)` correction needed by the activation term. -/
theorem activation_correction : (p : ℝ) ^ (-(1 / 4) : ℝ) < 1289 / 1000 := by
  have hp4 : ((1000 : ℝ) / 1289) ^ 4 < (p : ℝ) := by rw [p_eq]; norm_num
  have hroot : (1000 : ℝ) / 1289 < (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 1000 / 1289)
      (Real.rpow_nonneg p_pos.le _) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul p_pos.le]
    norm_num [Real.rpow_one, Real.rpow_ofNat]
    convert hp4 using 2 <;> norm_num
  rw [Real.rpow_neg p_pos.le]
  calc ((p : ℝ) ^ (1 / 4 : ℝ))⁻¹ < (1000 / 1289 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hroot
    _ = 1289 / 1000 := by norm_num

/-- Generator tilt, Chen (3), deduced from the exact integer-power certificate. -/
theorem generator_tilt :
    (rho : ℝ) * ((p : ℝ) ^ ((mu : ℝ) - 1 / 4) + 3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) < (u : ℝ) := by
  have ha : (A : ℝ) = (rho : ℝ) * (3 + 1289 * (v : ℝ) / 1000) := by norm_cast
  have hpw : (A : ℝ) ^ (8 : ℕ) * (p : ℝ) ^ (83 : ℕ) < ((u : ℝ) * (v : ℝ)) ^ (8 : ℕ) := by
    exact_mod_cast generator_power
  rw [← eighth_pow (s := (mu : ℝ)) p_pos.le 83 (by norm_num [mu]), ← mul_pow] at hpw
  have hprod : (A : ℝ) * (p : ℝ) ^ (mu : ℝ) < (u : ℝ) * (v : ℝ) :=
    lt_of_pow_lt_pow_left₀ 8 (mul_nonneg u_pos.le v_pos.le) hpw
  have hv := v_pos
  have hq := Real.rpow_pos_of_pos p_pos (mu : ℝ)
  have h1 := mul_lt_mul_of_pos_left activation_correction hq
  rw [← Real.rpow_add p_pos] at h1
  rw [show (mu : ℝ) + -(1 / 4 : ℝ) = (mu : ℝ) - 1 / 4 by ring] at h1
  calc (rho : ℝ) * ((p : ℝ) ^ ((mu : ℝ) - 1 / 4) + 3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ))
      < (rho : ℝ) * ((p : ℝ) ^ (mu : ℝ) * (1289 / 1000 : ℝ) + 3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) :=
        mul_lt_mul_of_pos_left (add_lt_add_left h1 _) rho_pos
    _ = (A : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ) := by rw [ha]; field_simp; ring
    _ < (u : ℝ) := (div_lt_iff₀ hv).2 hprod

/-- Witness tilt, Chen (3), with the changed value `w = 1 / 4088`. -/
theorem witness_tilt : (1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ) < (w : ℝ) := by
  have hpw : (1 - (p : ℝ)) ^ (8 : ℕ) * (p : ℝ) ^ (84 : ℕ) < ((w : ℝ) * (v : ℝ)) ^ (8 : ℕ) := by
    exact_mod_cast witness_power
  rw [← eighth_pow (s := (nu : ℝ)) p_pos.le 84 (by norm_num [nu]), ← mul_pow] at hpw
  apply (div_lt_iff₀ v_pos).2
  exact lt_of_pow_lt_pow_left₀ 8 (mul_nonneg w_pos.le v_pos.le) hpw

/-- The real-valued scalar premises used by Chen (3)–(4). -/
def ScalarPremises : Prop :=
    (rho : ℝ) * ((p : ℝ) ^ ((mu : ℝ) - 1 / 4) + 3 * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) ≤ (u : ℝ) ∧
    (1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ) ≤ (w : ℝ) ∧
    0 < (d : ℝ) ∧ (d : ℝ) < -Real.log (p : ℝ) ∧
    0 < (gamma : ℝ) ∧ (gamma : ℝ) ≤ (rho : ℝ) / 4 ∧ 0 < (slack B : ℝ) ∧
    (1 - (t : ℝ)) * ((gamma : ℝ) * kappa + (a0 : ℝ)) / (K : ℝ) ≤ 1 / 4

theorem scalar_premises : ScalarPremises := by
  refine ⟨generator_tilt.le, witness_tilt.le, ?_, decay_lt_log, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast decay_pos
  · exact_mod_cast gamma_pos
  · exact_mod_cast gamma_le
  · exact_mod_cast slack_B_pos
  · norm_num [t, gamma, kappa, a0, K, bY, toll, cub, d, rho, mu, nu, u, w, v, p]

end TightCorner


