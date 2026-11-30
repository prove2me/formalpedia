-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.K6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:45:38.667918+00:00
-- url     : https://prove2.me/submissions/27085f4c-f521-45b8-aa75-a34c1a0fddc3

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Theorems.hex_af.hex_fb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_cW_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
private theorem reciprocal_bounds_of_eleven_le {L x y z : ℝ} (hL : 11 ≤ L) (hx : x = L⁻¹) (hy : y = (L - 1)⁻¹)
    (hz : z = (L - 2)⁻¹) :
    L * x = 1 ∧ L * y = 1 + y ∧ (L - 2) * z = 1 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    x ≤ 1 / 11 ∧ y ≤ 1 / 10 ∧ z ≤ 1 / 9 ∧ y ≤ 11 / 10 * x ∧ z ≤ 11 / 9 * x ∧
    y = x + x * y := by
  subst hx hy hz
  have h0 : (0:ℝ) < L := by linarith
  have h1 : (0:ℝ) < L - 1 := by linarith
  have h2 : (0:ℝ) < L - 2 := by linarith
  have e0 : L * L⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have e1 : (L - 1) * (L - 1)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
  have e2 : (L - 2) * (L - 2)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
  have p0 : 0 < L⁻¹ := inv_pos.mpr h0
  have p1 : 0 < (L - 1)⁻¹ := inv_pos.mpr h1
  have p2 : 0 < (L - 2)⁻¹ := inv_pos.mpr h2
  have q0 : L⁻¹ ≤ 1 / 11 := by nlinarith [mul_le_mul_of_nonneg_left hL p0.le]
  have q1 : (L - 1)⁻¹ ≤ 1 / 10 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (10:ℝ) ≤ L - 1 by linarith) p1.le]
  have q2 : (L - 2)⁻¹ ≤ 1 / 9 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (9:ℝ) ≤ L - 2 by linarith) p2.le]
  have iy : (L - 1)⁻¹ = L⁻¹ + L⁻¹ * (L - 1)⁻¹ := by
    linear_combination (-(L - 1)⁻¹) * e0 + L⁻¹ * e1
  have iz : (L - 2)⁻¹ = L⁻¹ + 2 * (L⁻¹ * (L - 2)⁻¹) := by
    linear_combination (-(L - 2)⁻¹) * e0 + L⁻¹ * e2
  refine ⟨e0, by linear_combination e1, e2, p0, p1, p2, q0, q1, q2, ?_, ?_, iy⟩
  · nlinarith [mul_le_mul_of_nonneg_left q1 p0.le]
  · nlinarith [mul_le_mul_of_nonneg_left q2 p0.le]
private theorem logb_two_mul_natCast_nonneg_of_eleven_le (l n : ℕ) (hl : 11 ≤ l) : 0 ≤ Real.logb l (2 * (n : ℝ)) := by
  have hL : (1:ℝ) < l := by
    have : (11:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · apply Real.logb_nonneg hL
    have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
private theorem mul_two_mul_sub_one_div_sq_eq (v L y : ℝ) (hy : y = (L - 1)⁻¹)
    (eLy : L * y = 1 + y) : v * (2 * L - 1) / (L - 1) ^ 2 = v * (2 * y + y ^ 2) := by
  have key : (2 * L - 1) * y ^ 2 = 2 * y + y ^ 2 := by linear_combination (2 * y) * eLy
  rw [← key, hy, inv_pow]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (b w S η H : ℕ) (hηb : 20 * η ≤ b) (hSb : 20 * S ≤ b)
    (hwb : 20 * w ≤ b) (hH : H ≤ b + 2 * η + S)
    (hsm : 40 * Sg l (b + η + S) w S η ≤ (b : ℝ) / 4) (a : ℕ)
    (ha : (a : ℝ) ≤ (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + cW l H + 1) :
    2 * a + η + 1 ≤ b := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (l:ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((l:ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((l:ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨eLx, eLy, eLz, px, py, pz, hx1, hy1, hz1, hyx, hzx, iy⟩ := reciprocal_bounds_of_eleven_le hL hx hy hz
  have hg' := logb_two_mul_natCast_nonneg_of_eleven_le l (b + η + S) hl
  have t1 : 0 ≤ ((b + η + S : ℕ) : ℝ) / (l:ℝ) ^ 2 := by positivity
  have t2 : 0 ≤ ((w:ℝ) + S + η) / l := by positivity
  unfold Sg at hsm
  have hb160 : (160:ℝ) ≤ b := by linarith
  have hb1 : 1 ≤ b := by exact_mod_cast (show (1:ℝ) ≤ b by linarith)
  have hc := cW_le l hl (b + η + S) η H (by omega) (by omega)
  have hfrac : (H:ℝ) * (2 * l - 1) / ((l:ℝ) - 1) ^ 2 ≤ (H:ℝ) * (21 / 100) := by
    rw [mul_two_mul_sub_one_div_sq_eq _ _ _ hy eLy]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hy1 py.le]
  have hHr : (H:ℝ) ≤ b + 2 * η + S := by exact_mod_cast hH
  have hηr : 20 * (η:ℝ) ≤ b := by exact_mod_cast hηb
  have hSr : 20 * (S:ℝ) ≤ b := by exact_mod_cast hSb
  have key : 2 * (a:ℝ) + η + 1 ≤ b := by linarith
  exact_mod_cast key
end Formalism.MainNotions.N.FrobeniusPowerSeries
