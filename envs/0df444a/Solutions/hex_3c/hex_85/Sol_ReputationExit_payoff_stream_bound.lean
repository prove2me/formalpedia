-- Prove2me | solution 1 for ReputationExit.payoff_stream_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:21:58.561077+00:00
-- url     : https://prove2.me/submissions/ace82963-e1bc-4e0b-ad13-93bd9c6b49bc

import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace ReputationExit

open Set

/-- **Payoff streams under vanishing survival** (proof of Theorem 2, p. 37): if every per-period
survival probability is at most `p < 1` and stage payoffs are bounded by `1`, the payoff stream
`∑ₜ vₜ ∏_{s ≤ t} fₛ` converges and is bounded in absolute value by `p / (1 - p)`. -/
theorem payoff_stream_bound_main {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (f v : ℕ → ℝ)
    (hf : ∀ t, f t ∈ Icc 0 p) (hv : ∀ t, |v t| ≤ 1) :
    Summable (fun t => v t * ∏ s ∈ Finset.range (t + 1), f s) ∧
    |∑' t, v t * ∏ s ∈ Finset.range (t + 1), f s| ≤ p / (1 - p) := by
  have hprod : ∀ t, 0 ≤ ∏ s ∈ Finset.range (t + 1), f s ∧
      ∏ s ∈ Finset.range (t + 1), f s ≤ p ^ (t + 1) := by
    intro t
    refine ⟨Finset.prod_nonneg (fun s _ => (hf s).1), ?_⟩
    calc ∏ s ∈ Finset.range (t + 1), f s ≤ ∏ _s ∈ Finset.range (t + 1), p :=
          Finset.prod_le_prod (fun s _ => (hf s).1) (fun s _ => (hf s).2)
      _ = p ^ (t + 1) := by rw [Finset.prod_const, Finset.card_range]
  have hbound : ∀ t, ‖v t * (∏ s ∈ Finset.range (t + 1), f s)‖ ≤ p * p ^ t := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hprod t).1, ← pow_succ']
    calc |v t| * ∏ s ∈ Finset.range (t + 1), f s ≤ 1 * p ^ (t + 1) :=
          mul_le_mul (hv t) (hprod t).2 (hprod t).1 zero_le_one
      _ = p ^ (t + 1) := one_mul _
  have hg : Summable (fun t : ℕ => p * p ^ t) :=
    (summable_geometric_of_lt_one hp0 hp1).mul_left p
  have hs : Summable (fun t => v t * ∏ s ∈ Finset.range (t + 1), f s) :=
    Summable.of_norm_bounded hg hbound
  refine ⟨hs, ?_⟩
  calc |∑' t, v t * ∏ s ∈ Finset.range (t + 1), f s|
      = ‖(∑' t, v t * ∏ s ∈ Finset.range (t + 1), f s)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, p * p ^ t := tsum_of_norm_bounded hg.hasSum hbound
    _ = p / (1 - p) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hp0 hp1, div_eq_mul_inv]

end ReputationExit

open Set in
theorem solution {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (f v : ℕ → ℝ)
    (hf : ∀ t, f t ∈ Icc 0 p) (hv : ∀ t, |v t| ≤ 1) :
    Summable (fun t => v t * ∏ s ∈ Finset.range (t + 1), f s) ∧
    |∑' t, v t * ∏ s ∈ Finset.range (t + 1), f s| ≤ p / (1 - p) :=
  ReputationExit.payoff_stream_bound_main hp0 hp1 f v hf hv
