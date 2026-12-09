-- Prove2me | solution 1 for Helfgott.cor_7_1_3_char_T0_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T07:14:14.036945+00:00
-- url     : https://prove2.me/submissions/b04e3945-c0f7-409c-baef-2b9f54a75775

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError

open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_char_T0_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    max (10 * π * |δ|) 50 ≤ 1e8 / q := by
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℕ) < q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  refine max_le ?_ ?_
  · have hd : |δ| ≤ 1.2e6 / q := by
      have h4 : (4 * 300000 : ℝ) = 1.2e6 := by norm_num
      calc |δ| ≤ 4 * 300000 / q := hδ
        _ = 1.2e6 / q := by rw [h4]
    have hdq : |δ| * q ≤ 1.2e6 := by
      have h := mul_le_mul_of_nonneg_right hd hq0.le
      rwa [div_mul_cancel₀ _ hq0.ne'] at h
    have hπ : π ≤ 3.1416 := Real.pi_lt_d4.le
    rw [le_div_iff₀ hq0]
    have hstep : 10 * π * |δ| * q ≤ 10 * 3.1416 * 1.2e6 := by
      have h2 : 10 * π ≤ 10 * 3.1416 := by nlinarith [hπ]
      calc 10 * π * |δ| * q = (10 * π) * (|δ| * q) := by ring
        _ ≤ (10 * 3.1416) * 1.2e6 := mul_le_mul h2 hdq (by positivity) (by norm_num)
    nlinarith [hstep]
  · rw [le_div_iff₀ hq0]
    nlinarith [hq]


end Helfgott

open Helfgott in
/-- The truncation `T₀ = 10⁸/q` dominates `max(10π|δ|, 50)`. -/
theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hq : (q : ℝ) ≤ 300000) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    max (10 * π * |δ|) 50 ≤ 1e8 / q :=
  cor_7_1_3_char_T0_book hy hq2 hq hδ
