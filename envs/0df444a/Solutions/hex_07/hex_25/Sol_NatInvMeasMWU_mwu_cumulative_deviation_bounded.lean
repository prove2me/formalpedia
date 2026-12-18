-- Prove2me | solution 1 for NatInvMeasMWU.mwu_cumulative_deviation_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:34:44.569896+00:00
-- url     : https://prove2.me/submissions/9555d245-f5f9-4815-9711-228ba5b5ed61

import Mathlib
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology

namespace MWUAux
open NatInvMeasMWU

theorem fMW_mem_Ioo (a b x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < fMW a b x ∧ fMW a b x < 1 := by
  have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
  have hT : 0 < (1 - x) * Real.exp (a * (x - b)) := mul_pos (by linarith) hE
  have hD : 0 < x + (1 - x) * Real.exp (a * (x - b)) := by linarith
  unfold fMW
  refine ⟨div_pos hx0 hD, ?_⟩
  rw [div_lt_one hD]; linarith

theorem log_odds_step (a b x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (fMW a b x / (1 - fMW a b x)) = Real.log (x / (1 - x)) - a * (x - b) := by
  have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
  have hT : 0 < (1 - x) * Real.exp (a * (x - b)) := mul_pos (by linarith) hE
  have hD : 0 < x + (1 - x) * Real.exp (a * (x - b)) := by linarith
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have key : fMW a b x / (1 - fMW a b x) = x / (1 - x) / Real.exp (a * (x - b)) := by
    unfold fMW
    field_simp
    ring
  rw [key, Real.log_div (div_pos hx0 h1x).ne' hE.ne', Real.log_exp]

theorem log_odds_mono {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) :
    Real.log (s / (1 - s)) ≤ Real.log (t / (1 - t)) := by
  apply Real.log_le_log (div_pos hs0 (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end MWUAux

open NatInvMeasMWU MWUAux

theorem solution (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) :
    (∀ n : ℕ, 0 < mwuTraj a b x n ∧ mwuTraj a b x n < 1) ∧
    ∃ C : ℝ, ∀ T : ℕ, |∑ n ∈ Finset.range T, (mwuTraj a b x n - b)| ≤ C := by
  have hmem : ∀ n : ℕ, 0 < mwuTraj a b x n ∧ mwuTraj a b x n < 1 := by
    intro n
    induction n with
    | zero => simpa [mwuTraj] using ⟨hx0, hx1⟩
    | succ n ih =>
      have : mwuTraj a b x (n + 1) = fMW a b (mwuTraj a b x n) := by
        simp [mwuTraj, Function.iterate_succ_apply']
      rw [this]
      exact fMW_mem_Ioo a b _ ih.1 ih.2
  refine ⟨hmem, ?_⟩
  set u : ℕ → ℝ := fun n => Real.log (mwuTraj a b x n / (1 - mwuTraj a b x n)) with hu
  have hstep : ∀ n, u (n + 1) = u n - a * (mwuTraj a b x n - b) := by
    intro n
    have : mwuTraj a b x (n + 1) = fMW a b (mwuTraj a b x n) := by
      simp [mwuTraj, Function.iterate_succ_apply']
    simp only [hu, this]
    exact log_odds_step a b _ (hmem n).1 (hmem n).2
  set φb := Real.log (b / (1 - b)) with hφb
  have hub : ∀ n, u n ≤ max (u 0) (φb + a * b) := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [hstep]
      rcases le_or_gt (mwuTraj a b x n) b with h | h
      · have hle : u n ≤ φb := log_odds_mono (hmem n).1 h hb1
        have : u n - a * (mwuTraj a b x n - b) ≤ φb + a * b := by
          nlinarith [(hmem n).1]
        exact this.trans (le_max_right _ _)
      · have : 0 < a * (mwuTraj a b x n - b) := mul_pos ha (by linarith)
        linarith
  have hlb : ∀ n, min (u 0) (φb - a * (1 - b)) ≤ u n := by
    intro n
    induction n with
    | zero => exact min_le_left _ _
    | succ n ih =>
      rw [hstep]
      rcases le_or_gt b (mwuTraj a b x n) with h | h
      · have hle : φb ≤ u n := log_odds_mono hb0 h (hmem n).2
        have : φb - a * (1 - b) ≤ u n - a * (mwuTraj a b x n - b) := by
          nlinarith [(hmem n).2]
        exact (min_le_right _ _).trans this
      · have : a * (mwuTraj a b x n - b) < 0 := mul_neg_of_pos_of_neg ha (by linarith)
        linarith
  have htel : ∀ T : ℕ, a * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) = u 0 - u T := by
    intro T
    induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_range_succ, mul_add, ih, hstep]; ring
  refine ⟨(|u 0| + |max (u 0) (φb + a * b)| + |min (u 0) (φb - a * (1 - b))|) / a,
    fun T => ?_⟩
  rw [le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, abs_of_pos ha, mul_comm, htel]
  have h1 := hub T
  have h2 := hlb T
  rw [abs_le]
  constructor
  · have := le_abs_self (max (u 0) (φb + a * b))
    have := neg_abs_le (u 0)
    have := abs_nonneg (min (u 0) (φb - a * (1 - b)))
    linarith
  · have := le_abs_self (u 0)
    have := neg_abs_le (min (u 0) (φb - a * (1 - b)))
    have := abs_nonneg (max (u 0) (φb + a * b))
    linarith
