-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_cocoercive_extended_step_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:42:49.992146+00:00
-- url     : https://prove2.me/submissions/8b3c950b-b26b-4007-8bed-0b7b9c4fc69c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive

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
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤
      (1 - α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  -- the equilibrium price is a fixed point of the projected update
  have hfix : ∀ j, max 0 (ls j + α * (Inst.totalExt (Inst.constExt g) j xstar - B j)) = ls j := by
    intro j
    rcases (hls j).eq_or_lt with h | h
    · rw [← h, zero_add]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith [hB j]))
    · have hb : Inst.totalExt (Inst.constExt g) j xstar = B j := by
        have := hcs j
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · linarith
      rw [hb, sub_self, mul_zero, add_zero]
      exact max_eq_right h.le
  -- one step contraction
  set t := 2 - α * C / μ with ht
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, div_le_iff₀ hμ]; linarith
  have hone : ∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ (1 - α * κ * t) * ∑ j, (lam k j - ls j) ^ 2 := by
    intro k
    set l := lam k with hl
    set dG : J → ℝ := fun j => Inst.totalExt (Inst.constExt g) j (xs l) -
      Inst.totalExt (Inst.constExt g) j xstar with hdG
    set D := ∑ j, (l j - ls j) ^ 2 with hD
    set P := -∑ j, (l j - ls j) * dG j with hP
    set Q := ∑ j, dG j ^ 2 with hQ
    have hxl := hxs l (hnn k)
    -- co-coercivity of the emission response
    have hcoc : μ * Q ≤ C * P :=
      lemma_4_1_emission_cocoercive N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl
    -- monotonicity: P ≥ 0
    have hP0 : 0 ≤ P := by
      have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl).1
      have : 0 ≤ μ * ∑ ip, (xs l ip - xstar ip) ^ 2 :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    -- strong monotonicity: P ≥ κ D
    have hκP : κ * D ≤ P := by
      have := hκ l (hnn k)
      linarith
    -- projection is nonexpansive
    have hproj : ∀ j, (lam (k + 1) j - ls j) ^ 2 ≤ ((l j - ls j) + α * dG j) ^ 2 := by
      intro j
      rw [hstep k j]
      conv_lhs => rw [← hfix j]
      have h := abs_max_sub_max_le_abs (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))
        (ls j + α * (Inst.totalExt (Inst.constExt g) j xstar - B j)) 0
      rw [max_comm (l j + _), max_comm (ls j + _)] at h
      have heq : l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) -
          (ls j + α * (Inst.totalExt (Inst.constExt g) j xstar - B j)) = (l j - ls j) + α * dG j := by
        simp only [hdG]; ring
      rw [heq] at h
      rw [← sq_abs, ← sq_abs ((l j - ls j) + α * dG j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hexp : ∑ j, ((l j - ls j) + α * dG j) ^ 2 = D - 2 * α * P + α ^ 2 * Q := by
      simp only [hD, hP, hQ]
      rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum : ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ D - 2 * α * P + α ^ 2 * Q := by
      rw [← hexp]
      exact Finset.sum_le_sum fun j _ => hproj j
    -- μ α² Q ≤ α² C P ≤ α μ P
    have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (C * P) := by
      have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
      linarith
    have h4 : α ^ 2 * Q ≤ α ^ 2 * C * P / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have hid : α ^ 2 * C * P / μ = 2 * α * P - α * t * P := by
      rw [ht]; field_simp; ring
    have hαt : 0 ≤ α * t := mul_nonneg hα.le ht0
    have h5 : α * t * (κ * D) ≤ α * t * P := mul_le_mul_of_nonneg_left hκP hαt
    nlinarith
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have hρ : 0 ≤ 1 - α * κ * t := by linarith
    calc ∑ j, (lam (m + 1) j - ls j) ^ 2 ≤ (1 - α * κ * t) * ∑ j, (lam m j - ls j) ^ 2 := hone m
      _ ≤ (1 - α * κ * t) * ((1 - α * κ * t) ^ m * ∑ j, (lam 0 j - ls j) ^ 2) :=
          mul_le_mul_of_nonneg_left ih hρ
      _ = (1 - α * κ * t) ^ (m + 1) * ∑ j, (lam 0 j - ls j) ^ 2 := by ring
