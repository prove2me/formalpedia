-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_last_iterate_residual_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:18.620319+00:00
-- url     : https://prove2.me/submissions/e76c2ff0-1a74-4436-b5e3-4b1e87dfbd0e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive
import Theorems.hex_9d.hex_11.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_residual_monotone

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
    ∀ n : ℕ, ((n : ℝ) + 1) * ∑ j, (lam (n + 1) j - lam n j) ^ 2 ≤ 2 * ∑ j, (lam 0 j - ls j) ^ 2 := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- residuals are nonincreasing
  have hmono := section_7_multi_pollutant_trial_and_error_residual_monotone N τ μ hμ hsm g B xs hxs α hα
    (by linarith) lam h0 hstep
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  -- firm nonexpansiveness of t ↦ max 0 t
  have hfirm : ∀ u v : ℝ, (max 0 u - max 0 v) ^ 2 ≤ (max 0 u - max 0 v) * (u - v) := by
    intro u v
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]; exact le_of_eq (by ring)
    · rw [max_eq_right hu, max_eq_left hv]; nlinarith
    · rw [max_eq_left hu, max_eq_right hv]; nlinarith
    · rw [max_eq_left hu, max_eq_left hv]; simp
  -- the equilibrium price is a fixed point of the projected update
  have hfix : ∀ j, max 0 (ls j + α * (Gt j xstar - B j)) = ls j := by
    intro j
    rcases (hls j).eq_or_lt with h | h
    · rw [← h, zero_add]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hα.le (by simp only [hGt]; linarith [hB j]))
    · have hb : Gt j xstar = B j := by
        have := hcs j
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · simp only [hGt]; linarith
      rw [hb, sub_self, mul_zero, add_zero]
      exact max_eq_right h.le
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  set R : ℕ → ℝ := fun k => ∑ j, (lam (k + 1) j - lam k j) ^ 2 with hR
  -- one step: R k ≤ 2 (D k - D (k+1))
  have hone : ∀ k, R k ≤ 2 * (D k - D (k + 1)) := by
    intro k
    set l := lam k with hl
    set dG : J → ℝ := fun j => Gt j (xs l) - Gt j xstar with hdG
    set P := -∑ j, (l j - ls j) * dG j with hP
    set Q := ∑ j, dG j ^ 2 with hQ
    have hxl := hxs l (hnn k)
    have hcoc : μ * Q ≤ C * P :=
      lemma_4_1_emission_cocoercive N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl
    have hP0 : 0 ≤ P := by
      have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl).1
      have : 0 ≤ μ * ∑ ip, (xs l ip - xstar ip) ^ 2 :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    -- per-coordinate estimate
    have hj : ∀ j, (lam (k + 1) j - l j) ^ 2 / 2 ≤ (l j - ls j) ^ 2 - (lam (k + 1) j - ls j) ^ 2 +
        2 * α * ((l j - ls j) * dG j) + 2 * α ^ 2 * dG j ^ 2 := by
      intro j
      have hf := hfirm (l j + α * (Gt j (xs l) - B j)) (ls j + α * (Gt j xstar - B j))
      rw [hfix j, ← hstep k j] at hf
      have heq : l j + α * (Gt j (xs l) - B j) - (ls j + α * (Gt j xstar - B j)) =
          (l j - ls j) + α * dG j := by
        simp only [hdG]; ring
      rw [heq] at hf
      nlinarith [sq_nonneg (lam (k + 1) j - l j - 2 * α * dG j)]
    have hsum : R k / 2 ≤ D k - D (k + 1) - 2 * α * P + 2 * α ^ 2 * Q := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
      simp only [hR, hD, hP, hQ, Finset.sum_div, mul_neg, sub_neg_eq_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at this
      linarith
    have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (C * P) := by
      have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
      linarith
    have h2 : α ^ 2 * (C * P) ≤ α * (μ * P) := by
      have : α * C * P ≤ μ * P := mul_le_mul_of_nonneg_right hαC hP0
      nlinarith
    have h3 : μ * (α ^ 2 * Q) ≤ μ * (α * P) := by nlinarith
    have h4 : α ^ 2 * Q ≤ α * P := le_of_mul_le_mul_left h3 hμ
    linarith
  -- telescoping
  have htel : ∀ n, ∑ k ∈ Finset.range n, R k ≤ 2 * (D 0 - D n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hone m
      linarith
  have hD0 : ∀ n, 0 ≤ D n := fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- monotone residuals
  have hanti : Antitone R := antitone_nat_of_succ_le fun k => hmono k
  intro n
  have hle : ∀ k ∈ Finset.range (n + 1), R n ≤ R k := fun k hk =>
    hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have := htel (n + 1)
  have := hD0 (n + 1)
  push_cast at hs
  change ((n : ℝ) + 1) * R n ≤ 2 * D 0
  linarith
