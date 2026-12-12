-- Prove2me | solution 1 for Helfgott.S2_le_637_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T04:49:11.338935+00:00
-- url     : https://prove2.me/submissions/801aa96a-8091-4c90-995a-4a9fb648eadc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3
import Theorems.hex_29.hex_e3.Thm_Helfgott_lemma_5_2_3_b_book

set_option maxHeartbeats 1000000

open Real Finset MeasureTheory
open ArithmeticFunction (moebius)
open TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs

theorem logSqSum_nonneg (W' W : ℝ) : 0 ≤ logSqSum W' W := by
  unfold logSqSum
  exact sum_nonneg fun p _ => by positivity

end TernaryGoldbach.MinorArcs

theorem solution {α x Q U' W' W : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x)
    (hqW : 2 * q < W) (hQW : 3.5 * W ≤ Q) (hW : 50000 ≤ W) (hW'W : W / 2 ≤ W') (hWW : W' ≤ W)
    (hU' : x / (2 * W) ≤ U') :
    TernaryGoldbach.MinorArcs.S2 α x U' W' W ≤
      (x / (4 * Nat.totient q * Real.log (W / (2 * q))) +
      q / Nat.totient q * (W / Real.log (W / (2 * q)))) *
      TernaryGoldbach.MinorArcs.logSqSum W' W := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hW0 : 0 < W := by linarith
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hy1 : 1 < W / (2 * q) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hlog : 0 < Real.log (W / (2 * q)) := Real.log_pos hy1
  have hL := logSqSum_nonneg W' W
  have h := Helfgott.lemma_5_2_3_b_book hq hcop hα hqW hQW hW hW'W hWW U' (x / W)
  rw [S2]
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hL
  set D := x / W - U'
  have hD : D ≤ x / (2 * W) := by
    simp only [D]; have : x / W - x / (2 * W) = x / (2 * W) := by field_simp; ring
    linarith
  have hJ : (⌈D / (2 * q)⌉₊ : ℝ) ≤ x / (4 * W * q) + 1 := by
    rcases le_or_gt D 0 with hD0 | hD0
    · rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hD0 (by positivity))]
      push_cast; positivity
    · have := (Nat.ceil_lt_add_one (show 0 ≤ D / (2 * q) by positivity)).le
      have : D / (2 * q) ≤ x / (4 * W * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hD (show (0 : ℝ) ≤ 4 * W * q by positivity)
        have h2 : x / (2 * W) * (4 * W * q) = x * (2 * q) := by field_simp; ring
        linarith
      linarith
  calc (⌈D / (2 * q)⌉₊ : ℝ) * (q / Nat.totient q * (W / Real.log (W / (2 * q))))
      ≤ (x / (4 * W * q) + 1) * (q / Nat.totient q * (W / Real.log (W / (2 * q)))) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by field_simp
