-- Prove2me | solution 1 for Helfgott.cor_12_2_5_book_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T15:08:13.154172+00:00
-- url     : https://prove2.me/submissions/7e7f5ef5-04d1-4171-8587-7b553606c919
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Theorems.hex_df.hex_32.Thm_Helfgott_prop_12_2_4_book
import Theorems.hex_3c.hex_80.Thm_Helfgott_prop_12_1_2_book
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius
open Helfgott

theorem solution {x δ₀ : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hQ₀ : 100000 ≤ Q₀) (hδ₀ : 1 ≤ δ₀)
    (hx : (20000 * (Q₀ : ℝ)) ^ 2 ≤ x / (2 * δ₀))
    (hρ : 2 * (Q₀ : ℝ) ≤ (2 * √(x / (2 * δ₀))) ^ (0.6 : ℝ)) :
    (∫ α in majorArcs δ₀ Q₀ x, ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (Real.log (2 * (Q₀ : ℝ)) + 2) / (Real.log (2 * √(x / (2 * δ₀))) + cE) *
        (∑' n, ‖a n‖ ^ 2) := by
  set Q : ℝ := √(x / (2 * δ₀)) with hQdef
  have hQ₀R : (100000 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hQ₀pos : (0 : ℝ) < (Q₀ : ℝ) := by linarith
  have hsqpos : (0 : ℝ) < (20000 * (Q₀ : ℝ)) ^ 2 := by positivity
  have hpos : (0 : ℝ) < x / (2 * δ₀) := by linarith [hx]
  have hδ0 : (0 : ℝ) < δ₀ := by linarith
  have hQle : 20000 * (Q₀ : ℝ) ≤ Q := by
    rw [hQdef]
    exact Real.le_sqrt_of_sq_le hx
  have hQpos : (0 : ℝ) < Q := by
    rw [hQdef]
    exact Real.sqrt_pos.2 hpos
  have h2Qpos : (0 : ℝ) < 2 * Q := by linarith
  have hlog : Real.log (2 * (Q₀ : ℝ)) ≤ 0.6 * Real.log (2 * Q) := by
    have hp : (0 : ℝ) < 2 * (Q₀ : ℝ) := by linarith
    have h := Real.log_le_log hp hρ
    rwa [Real.log_rpow h2Qpos] at h
  have hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤
        (Real.log (2 * (Q₀ : ℝ)) + 2) / (Real.log (2 * Q) + cE) * Gq q (2 * Q / (s * q)) := by
    intro q hq hev hq2 s hs hsq
    have hQ' : 20000 * (2 * (Q₀ : ℝ)) ≤ 2 * Q := by linarith
    have hQ₀' : 1e5 ≤ 2 * (Q₀ : ℝ) := by linarith
    exact prop_12_2_4_book hQ' hQ₀' hlog hq hq2 hs hsq
  have hQ₀1 : 1 ≤ (Q₀ : ℝ) := by linarith
  have hx12 : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2 := by
    have hfac : (20000 * (Q₀ : ℝ)) ^ 2 = 400000000 * (Q₀ : ℝ) ^ 2 := by ring
    have hq0sq : (0 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := sq_nonneg _
    have h1 : (Q₀ : ℝ) ^ 2 ≤ x / (2 * δ₀) := by nlinarith [hx, hfac, hq0sq]
    have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
    calc δ₀ * (Q₀ : ℝ) ^ 2 ≤ δ₀ * (x / (2 * δ₀)) := h2
      _ = x / 2 := by field_simp
  exact prop_12_1_2_book hprime hsummable hδ₀ hQ₀1 hx12 hC
