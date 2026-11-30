-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.le_band_add_errorScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:42:26.955291+00:00
-- url     : https://prove2.me/submissions/8b31ad64-c55a-4972-ba37-0592ae51219c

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
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (b wm w S η b₁ : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hw : w ≤ wm) (hb₁ : b ≤ b₁) (hb₁' : b₁ ≤ b + η) (A σ s Cb : ℝ) (hCb : 2 ≤ Cb)
    (hA : A ≤ ((b₁ : ℝ) + S + η) / l + 5 / 2 * Sg l (b + η + S) wm S η) (hσ : σ ≤ 3 * Sg l (b + η + S) wm S η)
    (hth : (w : ℝ) < A + η + 2 * σ + 2)
    (hs : s ≤ max 1 ((w : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * Sg l (b + η + S) wm S η)) :
    s ≤ η * (if |(l : ℝ) * w - b| ≤
        Cb * ((l : ℝ) * η + (l : ℝ) * S + (b : ℝ) / l + w + (l : ℝ) * Real.logb l (2 * ((b + η + S : ℕ) : ℝ)))
        then 1 else 0) + 28 * Sg l (b + η + S) wm S η := by
  obtain ⟨e0, e1, p0, q0, p11, q10, hqp, e2⟩ := natCast_inv_and_sub_one_inv_bounds_of_eleven_le l hl
  obtain ⟨hES, n1, n2, n3, n4, hlg, hHc⟩ := real_bounds_logb_and_nonneg_inv_mul_of_eleven_le l hl b wm S η hb
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0:ℝ) < l := by linarith
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hη0 : (0:ℝ) ≤ η := by positivity
  have hS0 : (0:ℝ) ≤ S := by positivity
  have hw0 : (0:ℝ) ≤ w := by positivity
  have hb₁r : (b:ℝ) ≤ b₁ := by exact_mod_cast hb₁
  have hb₁r' : (b₁:ℝ) ≤ b + η := by exact_mod_cast hb₁'
  have hE1 : 1 ≤ Sg l (b + η + S) wm S η := by linarith
  have hηP := mul_le_mul_of_nonneg_left p11 hη0
  simp only [div_eq_mul_inv] at hA hs
  split_ifs with hc
  · rcases le_max_iff.mp hs with h' | h' <;> linarith
  · rw [not_le] at hc
    simp only [div_eq_mul_inv] at hc
    have a1 : 0 ≤ (l:ℝ) * η := by positivity
    have a2 : 0 ≤ (l:ℝ) * S := by positivity
    have a3 : 0 ≤ (b:ℝ) * (l:ℝ)⁻¹ := by positivity
    have a4 : 0 ≤ (l:ℝ) * Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := mul_nonneg hl0.le hlg
    have hX0 : 0 ≤ (l:ℝ) * η + l * S + b * (l:ℝ)⁻¹ + w +
        l * Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := by linarith
    have hCX := mul_le_mul_of_nonneg_right hCb hX0
    rcases lt_abs.mp hc with hc' | hc'
    · have hlw := mul_lt_mul_of_pos_left hth hl0
      have hA' := mul_le_mul_of_nonneg_left hA hl0.le
      have iA : (l:ℝ) * (((b₁:ℝ) + S + η) * (l:ℝ)⁻¹) = b₁ + S + η := by
        linear_combination ((b₁:ℝ) + S + η) * e0
      have hσ' := mul_le_mul_of_nonneg_left hσ hl0.le
      have hLE := mul_le_mul_of_nonneg_left hE1 hl0.le
      have hSl : (S:ℝ) ≤ l * S := by nlinarith
      have key : (l:ℝ) * η - 2 * η < 21 / 2 * ((l:ℝ) * Sg l (b + η + S) wm S η) := by
        linarith
      have hηb : (η:ℝ) ≤ 77 / 6 * Sg l (b + η + S) wm S η := by
        by_contra hcc
        push_neg at hcc
        linarith [mul_le_mul_of_nonneg_left hcc.le (show (0:ℝ) ≤ (l:ℝ) - 2 by linarith),
          mul_nonneg (show (0:ℝ) ≤ (l:ℝ) - 11 by linarith)
            (show (0:ℝ) ≤ Sg l (b + η + S) wm S η by linarith)]
      rcases le_max_iff.mp hs with h' | h' <;> linarith
    · have hlw : (l:ℝ) * w < b := by linarith
      have hwP := mul_lt_mul_of_pos_right hlw p0
      have iw : (l:ℝ) * w * (l:ℝ)⁻¹ = w := by linear_combination (w:ℝ) * e0
      have hbP := mul_le_mul_of_nonneg_right hb₁r p0.le
      rcases le_max_iff.mp hs with h' | h' <;> linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
