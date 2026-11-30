-- Prove2me | solution 2 for BitcoinSelfishMining.relative_revenue
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-29T15:27:27.896232+00:00
-- url     : https://prove2.me/submissions/0bb8418b-731b-4f8e-87dc-cd088b7c8e62

import Definitions.hex_06.hex_ce.Def_BitcoinSelfishMining
import Theorems.hex_e9.hex_f1.Thm_BitcoinSelfishMining_others_revenue_eq
import Theorems.hex_17.hex_38.Thm_BitcoinSelfishMining_pool_revenue_eq
import Theorems.hex_fe.hex_79.Thm_BitcoinSelfishMining_tail_sum

open BitcoinSelfishMining

private theorem denom_pos_aux {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) : 0 < denom α := by
  unfold denom
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - 2 * α) (by linarith : (0:ℝ) < 1 + α),
    mul_nonneg h0.le (sq_nonneg (α - 1 / 2))]

private theorem one_sub_pos {α : ℝ} (h1 : α < 1 / 2) : 0 < 1 - α := by linarith

private theorem one_sub_two_pos {α : ℝ} (h1 : α < 1 / 2) : 0 < 1 - 2 * α := by linarith

private theorem ratio_nonneg {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) : 0 ≤ α / (1 - α) :=
  div_nonneg h0.le (one_sub_pos h1).le

private theorem ratio_lt_one {α : ℝ} (h1 : α < 1 / 2) : α / (1 - α) < 1 :=
  (div_lt_one (one_sub_pos h1)).mpr (by linarith)

private theorem p1_nonneg {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    0 ≤ (α - 2 * α ^ 2) / denom α := by
  apply div_nonneg _ (denom_pos_aux h0 h1).le
  nlinarith

/-- Summability of the lead probabilities `n ↦ p_{n+1}`. -/
private theorem lead_summable {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    Summable (fun n : ℕ => stationary α (.lead n)) := by
  simp only [stationary]
  exact (summable_geometric_of_lt_one (ratio_nonneg h0 h1) (ratio_lt_one h1)).mul_right _

/-- `∑ n, r^n p₁ = p₁ (1 - α) / (1 - 2α)`. -/
private theorem lead_tsum {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    ∑' n : ℕ, stationary α (.lead n) = (α - 2 * α ^ 2) / denom α * (1 - α) / (1 - 2 * α) := by
  simp only [stationary]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (ratio_nonneg h0 h1) (ratio_lt_one h1)]
  have hD := (denom_pos_aux h0 h1).ne'
  have h1' := (one_sub_pos h1).ne'
  have h2' := (one_sub_two_pos h1).ne'
  field_simp
  ring

private theorem poolExpGain_zero (α γ : ℝ) : poolExpGain α γ .zero = 0 := by
  simp [poolExpGain, outcomeSum, poolGain]

private theorem poolExpGain_tie (α γ : ℝ) :
    poolExpGain α γ .tie = α * 2 + γ * (1 - α) * 1 := by
  simp [poolExpGain, outcomeSum, outcomeProb, poolGain]; ring

private theorem poolExpGain_lead0 (α γ : ℝ) : poolExpGain α γ (.lead 0) = 0 := by
  simp [poolExpGain, outcomeSum, poolGain]

private theorem poolExpGain_lead1 (α γ : ℝ) : poolExpGain α γ (.lead 1) = (1 - α) * 2 := by
  simp [poolExpGain, outcomeSum, outcomeProb, poolGain]; ring

private theorem poolExpGain_lead2 (α γ : ℝ) (n : ℕ) :
    poolExpGain α γ (.lead (n + 2)) = (1 - α) * 1 := by
  simp [poolExpGain, outcomeSum, outcomeProb, poolGain]; ring

private theorem othersExpGain_zero (α γ : ℝ) : othersExpGain α γ .zero = (1 - α) * 1 := by
  simp [othersExpGain, outcomeSum, outcomeProb, othersGain]; ring

private theorem othersExpGain_tie (α γ : ℝ) :
    othersExpGain α γ .tie = (1 - α) * (1 - γ) * 2 + γ * (1 - α) * 1 := by
  simp [othersExpGain, outcomeSum, outcomeProb, othersGain]; ring

private theorem othersExpGain_lead (α γ : ℝ) (n : ℕ) : othersExpGain α γ (.lead n) = 0 := by
  rcases n with _ | _ | n <;> simp [othersExpGain, outcomeSum, othersGain]

/-- Closed form of the pool's revenue rate over the common denominator. -/
private theorem pool_revenue_closed (α γ : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) :
    poolRevenue α γ =
      (α * (1 - α) ^ 2 * (4 * α + γ * (1 - 2 * α)) - α ^ 3) / denom α := by
  have hD := (denom_pos_aux h0 h1).ne'
  have h1' := (one_sub_pos h1).ne'
  have h2' := (one_sub_two_pos h1).ne'
  have h2'' : 1 - α * 2 ≠ 0 := by rwa [mul_comm]
  rw [pool_revenue_eq α γ h0 h1, tail_sum α h0 h1]
  simp only [stationary, pow_zero, one_mul, pow_one]
  field_simp
  ring

/-- Closed form of the honest miners' revenue rate over the common denominator. -/
private theorem others_revenue_closed (α γ : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) :
    othersRevenue α γ =
      ((1 - α) ^ 2 * α * (1 - 2 * α) * (2 - γ) + (1 - 2 * α) * (1 - α)) / denom α := by
  have hD := (denom_pos_aux h0 h1).ne'
  rw [others_revenue_eq]
  simp only [stationary]
  field_simp
  ring

/-- The total revenue rate is `(1 - α(1 + (2-α)α)) / denom α`. -/
private theorem total_revenue_closed (α γ : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) :
    poolRevenue α γ + othersRevenue α γ = (1 - α * (1 + (2 - α) * α)) / denom α := by
  rw [pool_revenue_closed α γ h0 h1, others_revenue_closed α γ h0 h1, ← add_div]
  congr 1
  ring

private theorem closed_denom_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    0 < 1 - α * (1 + (2 - α) * α) := by
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - 2 * α) (by linarith : (0:ℝ) < 1 + α),
    pow_pos h0 3]

/-- The pool's relative revenue equals the paper's closed form (eq. (10)):
`R = (α(1-α)²(4α + γ(1-2α)) - α³) / (1 - α(1 + (2-α)α))`. -/
theorem solution (α γ : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) :
    BitcoinSelfishMining.relativeRevenue α γ = BitcoinSelfishMining.closedForm α γ := by
  have hD := (denom_pos_aux h0 h1).ne'
  have hN := (closed_denom_pos h0 h1).ne'
  unfold relativeRevenue closedForm
  rw [total_revenue_closed α γ h0 h1, pool_revenue_closed α γ h0 h1, div_div_div_cancel_right₀ hD]
