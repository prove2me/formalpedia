-- Prove2me | Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
-- name    : TG16_SecondNumerics
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T07:11:56.059696+00:00
-- url     : https://prove2.me/theorems/34d8703a-aa8b-575f-af8b-34f57e062446
-- title:
--   Type I port chunk TG16_SecondNumerics
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_a2.hex_a0.Def_TG15_Eta2LogFourier
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/SecondNumerics.lean ====

/-!
# Numerical helpers for the second choice of parameters [H, §6.3.2]

We compare functions of `L = log T` (`T = x^{1/3} ≥ 6·10⁶`) and `s = log L` with powers of `L` by
expanding `exp` around a base point: `exp(s/2) ≥ exp(s₀/2)(1 + d/2 + d²/8)`, `d = s - s₀ ≥ 0`.
-/

open Real

namespace TernaryGoldbach.MinorArcs

theorem exp_six_tenths_le : rexp 0.6 ≤ 1.8223 := by
  have h := Real.exp_bound' (x := 0.6) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_fifteen_six_le : rexp 15.6 ≤ 6e6 := by
  have h1 : rexp 15.6 = rexp 1 ^ 15 * rexp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have h15 : rexp 1 ^ 15 ≤ 2.7182818286 ^ 15 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 15
  rw [h1]
  calc rexp 1 ^ 15 * rexp 0.6 ≤ 2.7182818286 ^ 15 * 1.8223 :=
        mul_le_mul h15 exp_six_tenths_le (Real.exp_pos _).le (by positivity)
    _ ≤ 6e6 := by norm_num

/-- `log T ≥ 15.6` for `T ≥ 6·10⁶`. -/
theorem fifteen_six_le_log {T : ℝ} (hT : 6e6 ≤ T) : 15.6 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_fifteen_six_le.trans hT

theorem log_fifteen_six_le : Real.log 15.6 ≤ 2.75 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : rexp 2.75 = rexp 1 ^ 2 * rexp 0.75 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have h2 : (2.7182818283 : ℝ) ^ 2 ≤ rexp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
  have h3 := Real.sum_le_exp_of_nonneg (x := 0.75) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  rw [h1]
  nlinarith [Real.exp_pos 0.75]

/-- `exp(s/2) ≥ exp(s₀/2)(1 + d/2 + d²/8)` for `d = s - s₀ ≥ 0`. -/
theorem exp_half_ge {s s₀ : ℝ} (h : s₀ ≤ s) :
    rexp (s₀ / 2) * (1 + (s - s₀) / 2 + (s - s₀) ^ 2 / 8) ≤ rexp (s / 2) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := (s - s₀) / 2) (by linarith)
  have e : rexp (s / 2) = rexp (s₀ / 2) * rexp ((s - s₀) / 2) := by
    rw [← Real.exp_add]; try ring_nf
  rw [e]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) h1) (Real.exp_pos _).le

/-- `√L ≥ √15.6 (1 + d/2 + d²/8)` with `d = log L - log 15.6`, for `L ≥ 15.6`. -/
theorem sqrt_ge_of_log {L : ℝ} (hL : 15.6 ≤ L) :
    √15.6 * (1 + (Real.log L - Real.log 15.6) / 2 + (Real.log L - Real.log 15.6) ^ 2 / 8) ≤ √L := by
  have hL0 : 0 < L := by linarith
  have h := exp_half_ge (Real.log_le_log (by norm_num) hL)
  have e1 : ∀ z : ℝ, 0 < z → rexp (Real.log z / 2) = √z := fun z hz => by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]; try ring_nf
  rwa [e1 _ hL0, e1 _ (by norm_num)] at h

theorem sqrt_fifteen_six_ge : (3.9496 : ℝ) ≤ √15.6 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- `γ < 0.5812`, from `γ < H₁₂₈ - log 128` (Mathlib's `eulerMascheroniSeq'` bound). -/
theorem eulerMascheroni_lt : eulerMascheroniConstant < 0.5812 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  have h1 : eulerMascheroniSeq' 128 = (harmonic 128 : ℝ) - Real.log 128 := by
    rw [eulerMascheroniSeq']; norm_num
  have hH : (harmonic 128 : ℝ) ≤ 5.4331471 := by
    have : harmonic 128 ≤ (54331471 / 10000000 : ℚ) := by
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have := (Rat.cast_le (K := ℝ)).2 this
    rw [Rat.cast_div] at this; norm_num at this ⊢
  have hl : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  linarith

/-- `e^γ ≤ 1.7882`. -/
theorem exp_gamma_le_sharp : rexp eulerMascheroniConstant ≤ 1.7882 := by
  refine (Real.exp_le_exp.2 eulerMascheroni_lt.le).trans ?_
  have h := Real.exp_bound' (x := 0.5812) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Taylor polynomial of degree 6. -/
noncomputable def taylor6 (f : ℝ) : ℝ := 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720

/-- `exp(n + f) ≤ e₊ⁿ (T₆(f) + f⁷/4410)` for `0 ≤ f ≤ 1`. -/
theorem exp_le_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    rexp (n + f) ≤ 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) := by
  have h := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  have e : rexp (n + f) = rexp 1 ^ n * rexp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; try ring_nf
  have he := Real.exp_one_lt_d9
  have hn : rexp 1 ^ n ≤ 2.7182818286 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he.le n
  have hf : rexp f ≤ taylor6 f + f ^ 7 / 4410 := by
    refine h.trans (le_of_eq ?_)
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (Real.exp_pos _).le (by positivity)

/-- `e₋ⁿ T₆(f) ≤ exp(n + f)` for `0 ≤ f`. -/
theorem exp_ge_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) :
    2.7182818283 ^ n * taylor6 f ≤ rexp (n + f) := by
  have h := Real.sum_le_exp_of_nonneg h0 7
  have e : rexp (n + f) = rexp 1 ^ n * rexp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; try ring_nf
  have he := Real.exp_one_gt_d9
  have hn : 2.7182818283 ^ n ≤ rexp 1 ^ n := pow_le_pow_left₀ (by norm_num) he.le n
  have hf : taylor6 f ≤ rexp f := by
    refine le_trans (le_of_eq ?_) h
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (by unfold taylor6; positivity) (pow_nonneg (Real.exp_pos 1).le n)

/-- Numerical upper bound for a logarithm: `log z ≤ n + f` if `z ≤ e₋ⁿ T₆(f)`. -/
theorem log_le_num {z : ℝ} (n : ℕ) (f : ℝ) (hz : 0 < z) (h0 : 0 ≤ f)
    (h : z ≤ 2.7182818283 ^ n * taylor6 f) : Real.log z ≤ n + f := by
  rw [Real.log_le_iff_le_exp hz]; exact h.trans (exp_ge_aux n h0)

/-- Numerical lower bound for a logarithm: `n + f ≤ log z` if `e₊ⁿ (T₆(f) + f⁷/4410) ≤ z`. -/
theorem le_log_num {z : ℝ} (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (h : 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) ≤ z) : (n : ℝ) + f ≤ Real.log z := by
  have hz : 0 < z := lt_of_lt_of_le (by unfold taylor6; positivity) h
  rw [Real.le_log_iff_exp_le hz]; exact (exp_le_aux n h0 h1).trans h

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/SecondParams.lean ====

/-!
# The second choice of parameters [H, (6.65)], modified

With `T = x^{1/3} ≥ 6·10⁶`: `U = ⌊1225 T⌋` ([H]: `500√6 T = 1224.74… T`), `V = ⌊T/3⌋`, and the
re-approximation parameter `Q₀ = T²/349 ≥ 3.5 x/U` ([H]: `Q = x/U`; see `NOTES.md`).
-/

open Real

namespace TernaryGoldbach.MinorArcs

/-- `U = ⌊1225 T⌋`. -/
noncomputable def U2 (T : ℝ) : ℕ := ⌊1225 * T⌋₊

/-- `V = ⌊T/3⌋`. -/
noncomputable def V2 (T : ℝ) : ℕ := ⌊T / 3⌋₊

/-- `Q₀ = T²/349`. -/
noncomputable def Q2 (T : ℝ) : ℝ := T ^ 2 / 349

section
variable {T : ℝ}

theorem U2_ge (_hT : 0 < T) : 1225 * T - 1 ≤ (U2 T : ℝ) := by
  unfold U2; have := Nat.lt_floor_add_one (1225 * T); linarith

theorem U2_le (hT : 0 < T) : (U2 T : ℝ) ≤ 1225 * T := by
  unfold U2; exact Nat.floor_le (by positivity)

theorem V2_ge (_hT : 0 < T) : T / 3 - 1 ≤ (V2 T : ℝ) := by
  unfold V2; have := Nat.lt_floor_add_one (T / 3); linarith

theorem V2_le (hT : 0 < T) : (V2 T : ℝ) ≤ T / 3 := by
  unfold V2; exact Nat.floor_le (by positivity)

theorem U2_ge' (hT : 6e6 ≤ T) : 1224.99 * T ≤ (U2 T : ℝ) := by
  have := U2_ge (by linarith : 0 < T); linarith

theorem V2_ge' (hT : 6e6 ≤ T) : 0.33333 * T ≤ (V2 T : ℝ) := by
  have := V2_ge (by linarith : 0 < T); linarith

theorem one_le_U2 (hT : 6e6 ≤ T) : 1 ≤ U2 T := by
  have := U2_ge' hT
  exact_mod_cast (show (1 : ℝ) ≤ U2 T by linarith)

theorem V2_ge_50000 (hT : 6e6 ≤ T) : (50000 : ℝ) ≤ V2 T := by
  have := V2_ge' hT; linarith

/-- `V₂ ≥ 2·10⁶` (the range of (2.19), `Prelim.sum_log_sq_primes_le`). -/
theorem V2_ge_2e6 (hT : 6e6 ≤ T) : (2000000 : ℝ) ≤ V2 T := by
  unfold V2
  exact_mod_cast Nat.le_floor (show ((2000000 : ℕ) : ℝ) ≤ T / 3 by norm_num; linarith)

theorem two_le_V2 (hT : 6e6 ≤ T) : 2 ≤ V2 T := by
  have := V2_ge_50000 hT
  exact_mod_cast (show (2 : ℝ) ≤ V2 T by linarith)

theorem U2_pos (hT : 6e6 ≤ T) : (0 : ℝ) < U2 T := by have := U2_ge' hT; linarith

/-- `x/U ≤ T²/1224.99`. -/
theorem xU2_le (hT : 6e6 ≤ T) : T ^ 3 / U2 T ≤ T ^ 2 / 1224.99 := by
  have h := U2_ge' hT
  have hT0 : 0 < T := by linarith
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [pow_pos hT0 3]

/-- `x/U ≥ T²/1225`. -/
theorem xU2_ge (hT : 6e6 ≤ T) : T ^ 2 / 1225 ≤ T ^ 3 / U2 T := by
  have h := U2_le (by linarith : 0 < T)
  have hT0 : 0 < T := by linarith
  rw [div_le_div_iff₀ (by norm_num) (U2_pos hT)]
  nlinarith [pow_pos hT0 2]

/-- `3.5 x/U ≤ Q₀`. -/
theorem Q2_ge (hT : 6e6 ≤ T) : 3.5 * (T ^ 3 / U2 T) ≤ Q2 T := by
  have h := xU2_le hT
  unfold Q2
  have : 3.5 * (T ^ 2 / 1224.99) ≤ T ^ 2 / 349 := by
    have : 0 ≤ T ^ 2 := sq_nonneg T
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  linarith

/-- `V ≤ x/U`. -/
theorem V2_le_xU (hT : 6e6 ≤ T) : (V2 T : ℝ) ≤ T ^ 3 / U2 T := by
  have h1 := V2_le (by linarith : 0 < T)
  have h2 := xU2_ge hT
  have : T / 3 ≤ T ^ 2 / 1225 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  linarith

theorem V2_le_x4 (hT : 6e6 ≤ T) : (V2 T : ℝ) ≤ T ^ 3 / 4 := by
  have h1 := V2_le (by linarith : 0 < T)
  have : T / 3 ≤ T ^ 3 / 4 := by
    have hT0 : 0 < T := by linarith
    have h2 : 2 ≤ T ^ 2 := by nlinarith
    have : 2 * T ≤ T ^ 3 := by
      have : T ^ 3 = T * T ^ 2 := by ring
      rw [this]; nlinarith
    linarith
  linarith

/-- `x ≤ Q₀²`. -/
theorem x_le_Q2_sq (hT : 6e6 ≤ T) : T ^ 3 ≤ Q2 T ^ 2 := by
  unfold Q2
  have hT0 : 0 < T := by linarith
  rw [div_pow, le_div_iff₀ (by norm_num)]
  nlinarith [pow_pos hT0 3]

/-- `U ≤ Q₀/2`. -/
theorem U2_le_Q2 (hT : 6e6 ≤ T) : (U2 T : ℝ) ≤ Q2 T / 2 := by
  have h := U2_le (by linarith : 0 < T)
  unfold Q2
  have : 1225 * T ≤ T ^ 2 / 349 / 2 := by
    rw [div_div, le_div_iff₀ (by norm_num)]; nlinarith
  linarith

theorem two_e_le_Q2 (hT : 6e6 ≤ T) : 2 * rexp 1 ≤ Q2 T := by
  have := Real.exp_one_lt_d9
  unfold Q2
  rw [le_div_iff₀ (by norm_num)]; nlinarith

end

end TernaryGoldbach.MinorArcs


