-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_ergodic_budget_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:35:21.837856+00:00
-- url     : https://prove2.me/submissions/86971631-712e-4e29-b870-3f3b1bc3facc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_d9.hex_c7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
      xbar ∈ N.feasible ∧
      ∀ j, (n : ℝ) * α * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- Fejér monotonicity: the co-coercive linear rate with κ = 0
  have hfej : ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 := by
    intro n
    have hκ0 : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
        ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
          Inst.totalExt (Inst.constExt g) j xstar) ≤ -(0 * ∑ j, (l j - ls j) ^ 2) := by
      intro l hl
      have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar
        (hxs l hl)).1
      have : 0 ≤ μ * ∑ ip, (xs l ip - xstar ip) ^ 2 :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [zero_mul, neg_zero]
      linarith
    have h := section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate N τ μ hμ hsm g B xs hxs
      ls hls xstar hxstar hB hcs 0 hκ0 α hα (by linarith) hαC lam h0 hstep n
    simpa using h
  -- telescoping: the price increase dominates the accumulated excess emissions
  have htel : ∀ n j, α * ∑ k ∈ Finset.range n,
      (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ≤ lam n j - lam 0 j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, hstep n j]
      have := le_max_right 0 (lam n j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j))
      linarith
  -- the price increase is at most twice the initial distance
  have hbound : ∀ n j, lam n j - lam 0 j ≤ 2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) := by
    intro n j
    have h1 : |lam n j - ls j| ≤ Real.sqrt (∑ j, (lam n j - ls j) ^ 2) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (lam n j - ls j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h2 : |lam 0 j - ls j| ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (lam 0 j - ls j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h3 := Real.sqrt_le_sqrt (hfej n)
    have h4 := le_abs_self (lam n j - ls j)
    have h5 := neg_abs_le (lam 0 j - ls j)
    linarith
  intro n hn xbar
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfeas : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hnn k)).1
  refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun j => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun k _ => (hfeas k).1 ip) hnpos.le
  · simp only [xbar]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k ∈ Finset.range n, ∑ p : N.P i, xs (lam k) ⟨i, p⟩ = N.d i :=
      fun k _ => (hfeas k).2 i
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · have hG : Inst.totalExt (Inst.constExt g) j xbar =
        (∑ k ∈ Finset.range n, Inst.totalExt (Inst.constExt g) j (xs (lam k))) / n := by
      simp only [xbar, Inst.totalExt, Inst.constExt]
      simp only [Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ip _ => ?_
      ring
    have hS : ∑ k ∈ Finset.range n, (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) =
        ∑ k ∈ Finset.range n, Inst.totalExt (Inst.constExt g) j (xs (lam k)) - n * B j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e : (n : ℝ) * α * (Inst.totalExt (Inst.constExt g) j xbar - B j) =
        α * ∑ k ∈ Finset.range n, (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) := by
      rw [hG, hS]
      field_simp
    rw [e]
    exact (htel n j).trans (hbound n j)
