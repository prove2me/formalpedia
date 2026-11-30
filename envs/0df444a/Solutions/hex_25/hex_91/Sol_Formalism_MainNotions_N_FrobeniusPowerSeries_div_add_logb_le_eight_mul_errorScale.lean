-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.div_add_logb_le_eight_mul_errorScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:11:23.61947+00:00
-- url     : https://prove2.me/submissions/b87a8e3d-d754-4de3-b473-e67957134410

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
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
private theorem natCast_inv_and_sub_one_inv_bounds_of_eleven_le (l : ℕ) (hl : 11 ≤ l) :
    (l:ℝ) * (l:ℝ)⁻¹ = 1 ∧ ((l:ℝ) - 1) * ((l:ℝ) - 1)⁻¹ = 1 ∧ 0 < (l:ℝ)⁻¹ ∧ 0 < ((l:ℝ) - 1)⁻¹ ∧
      (l:ℝ)⁻¹ ≤ 1 / 11 ∧ ((l:ℝ) - 1)⁻¹ ≤ 1 / 10 ∧ ((l:ℝ) - 1)⁻¹ ≤ 11 / 10 * (l:ℝ)⁻¹ ∧
      ((l:ℝ) - 1)⁻¹ - (l:ℝ)⁻¹ = (l:ℝ)⁻¹ * ((l:ℝ) - 1)⁻¹ := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (0:ℝ) < l := by linarith
  have h1 : (0:ℝ) < (l:ℝ) - 1 := by linarith
  have e0 : (l:ℝ) * (l:ℝ)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have e1 : ((l:ℝ) - 1) * ((l:ℝ) - 1)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
  have p0 : 0 < (l:ℝ)⁻¹ := inv_pos.mpr h0
  have q0 : 0 < ((l:ℝ) - 1)⁻¹ := inv_pos.mpr h1
  have e2 : ((l:ℝ) - 1)⁻¹ - (l:ℝ)⁻¹ = (l:ℝ)⁻¹ * ((l:ℝ) - 1)⁻¹ := by
    linear_combination (-((l:ℝ) - 1)⁻¹) * e0 + (l:ℝ)⁻¹ * e1
  have p11 : (l:ℝ)⁻¹ ≤ 1 / 11 := by
    have := mul_le_mul_of_nonneg_right hL p0.le
    linarith
  have q10 : ((l:ℝ) - 1)⁻¹ ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ (l:ℝ) - 1 by linarith) q0.le
    linarith
  have hqp : ((l:ℝ) - 1)⁻¹ ≤ 11 / 10 * (l:ℝ)⁻¹ := by
    have := mul_le_mul_of_nonneg_left q10 p0.le
    linarith
  exact ⟨e0, e1, p0, q0, p11, q10, hqp, e2⟩
private theorem logb_natCast_nonneg_of_one_le_of_eleven_le (l : ℕ) (hl : 11 ≤ l) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb l x := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  exact Real.logb_nonneg (by linarith) hx
private theorem logb_natCast_le_logb_of_le_of_eleven_le (l : ℕ) (hl : 11 ≤ l) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb l x ≤ Real.logb l y := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  exact Real.logb_le_logb_of_le (by linarith) hx hxy
private theorem real_bounds_logb_and_nonneg_inv_mul_of_eleven_le (l : ℕ) (hl : 11 ≤ l) (b wm S η : ℕ) (hb : 1 ≤ b) :
    Sg l (b + η + S) wm S η = ((b + η + S : ℕ) : ℝ) * ((l:ℝ)⁻¹) ^ 2 + (wm:ℝ) * (l:ℝ)⁻¹ +
      (S:ℝ) * (l:ℝ)⁻¹ + (η:ℝ) * (l:ℝ)⁻¹ + Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) + 1 ∧
    0 ≤ ((b + η + S : ℕ) : ℝ) * ((l:ℝ)⁻¹) ^ 2 ∧ 0 ≤ (wm:ℝ) * (l:ℝ)⁻¹ ∧ 0 ≤ (S:ℝ) * (l:ℝ)⁻¹ ∧
    0 ≤ (η:ℝ) * (l:ℝ)⁻¹ ∧ 0 ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) ∧
    ((b + η + S : ℕ) : ℝ) = (b:ℝ) + η + S := by
  have hHc : ((b + η + S : ℕ) : ℝ) = (b:ℝ) + η + S := by push_cast; ring
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hη0 : (0:ℝ) ≤ η := by positivity
  have hS0 : (0:ℝ) ≤ S := by positivity
  refine ⟨?_, by positivity, by positivity, by positivity, by positivity,
    logb_natCast_nonneg_of_one_le_of_eleven_le l hl (by rw [hHc]; linarith), hHc⟩
  unfold Sg
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (b wm S η b₁ H : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hb₁ : b ≤ b₁) (hb₁' : b₁ ≤ b + η) (hH : H ≤ b + 2 * η + S) (a : ℝ) (ha0 : 1 ≤ a)
    (ha : a ≤ (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + cW l H + 1) :
    (3 * a + S + 2 * η - 2) / ((l : ℝ) - 1) + Real.logb l ((b₁ : ℝ) + η - 1) ≤ 8 * Sg l (b + η + S) wm S η := by
  obtain ⟨e0, e1, p0, q0, p11, q10, hqp, e2⟩ := natCast_inv_and_sub_one_inv_bounds_of_eleven_le l hl
  obtain ⟨hES, n1, n2, n3, n4, hlg, hHc⟩ := real_bounds_logb_and_nonneg_inv_mul_of_eleven_le l hl b wm S η hb
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0:ℝ) < l := by linarith
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hη0 : (0:ℝ) ≤ η := by positivity
  have hS0 : (0:ℝ) ≤ S := by positivity
  have hH0 : (0:ℝ) ≤ H := by positivity
  have hHr : (H:ℝ) ≤ b + 2 * η + S := by exact_mod_cast hH
  have hb₁r : (b:ℝ) ≤ b₁ := by exact_mod_cast hb₁
  have hb₁r' : (b₁:ℝ) ≤ b + η := by exact_mod_cast hb₁'
  have hlc : ((cW l H : ℕ) : ℝ) ≤ 2 + Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := by
    have hlogH : Real.logb l ((H:ℝ) + 1) ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) :=
      logb_natCast_le_logb_of_le_of_eleven_le l hl (by linarith) (by rw [hHc]; linarith)
    have hlogH0 : 0 ≤ Real.logb l ((H:ℝ) + 1) := logb_natCast_nonneg_of_one_le_of_eleven_le l hl (by linarith)
    have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1 + Real.logb l ((H:ℝ) + 1) by linarith)
    unfold cW
    linarith
  have hlb : Real.logb l ((b₁:ℝ) + η - 1) ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := by
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ (b₁:ℝ) + η - 1 by linarith) with hz | hz
    · rw [← hz, Real.logb_zero]; exact hlg
    · exact logb_natCast_le_logb_of_le_of_eleven_le l hl hz (by rw [hHc]; linarith)
  simp only [div_eq_mul_inv, ← inv_pow] at ha ⊢
  have g1 := mul_le_mul_of_nonneg_right ha q0.le
  have hT : (2 * (l:ℝ) - 1) * ((l:ℝ) - 1)⁻¹ ≤ 21 / 10 := by linarith
  have hQ2 := mul_le_mul hqp hqp q0.le (by positivity)
  have g2 := mul_le_mul (mul_le_mul_of_nonneg_left hT hH0) hQ2 (mul_nonneg q0.le q0.le)
    (by positivity)
  have g3 := mul_le_mul_of_nonneg_right
    (show (H:ℝ) ≤ ((b + η + S : ℕ) : ℝ) + η by rw [hHc]; linarith) (mul_nonneg p0.le p0.le)
  have g4 := mul_le_mul_of_nonneg_left p11 n4
  have g5 := mul_le_mul_of_nonneg_right hlc q0.le
  have g6 := mul_le_mul_of_nonneg_left q10
    (show (0:ℝ) ≤ 2 + Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) by linarith)
  have g7 := mul_le_mul_of_nonneg_left hqp (show (0:ℝ) ≤ (S:ℝ) + 2 * η by positivity)
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
