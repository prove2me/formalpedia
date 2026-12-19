-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_cumulative_potential_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:48:23.352041+00:00
-- url     : https://prove2.me/submissions/530ab6fd-a195-4c60-b4bf-40b4f17d58af

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_d9.hex_c7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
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
    ∀ n : ℕ,
      -(2 * (∑ j, ls j) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2)) ≤
        α * ∑ k ∈ Finset.range n, (Φ (xs (lam k)) - Φ xstar) ∧
      α * ∑ k ∈ Finset.range n, (Φ (xs (lam k)) - Φ xstar) ≤
        (∑ j, lam 0 j ^ 2) / 2 + α ^ 2 / 2 * ∑ k ∈ Finset.range n, ∑ j,
          (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  obtain ⟨G, hG⟩ : ∃ G : ℕ → J → ℝ, ∀ k j, G k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) :=
    ⟨_, fun _ _ => rfl⟩
  have hv := hsup ls hls xstar hxstar
  -- upper bound per round (weak duality): Φ(x^k) - Φ(x*) ≤ ⟨λ^k, B - G^k⟩
  have hk : ∀ k, Φ (xs (lam k)) - Φ xstar ≤ ∑ j, lam k j * (B j - G k j) := by
    intro k
    have hvk := (hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k))).1
    have h := hv.2 (lam k)
    rw [hv.1, hvk] at h
    simp only [← hG] at h
    have e1 : ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar +
        ∑ j, (lam k j - ls j) * Inst.totalExt (Inst.constExt g) j xstar - ∑ j, lam k j * G k j =
        ∑ j, lam k j * (B j - G k j) +
          ∑ j, lam k j * (Inst.totalExt (Inst.constExt g) j xstar - B j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, lam k j * (Inst.totalExt (Inst.constExt g) j xstar - B j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hnn k j) (by linarith [hB j])
    linarith
  -- lower bound per round: Φ(x^k) - Φ(x*) ≥ -⟨λ*, G^k - B⟩
  have hlow : ∀ k, -∑ j, ls j * (G k j - B j) ≤ Φ (xs (lam k)) - Φ xstar := by
    intro k
    have hvk := (hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k)))
    have h := hvk.2 ls
    rw [hv.1, hvk.1] at h
    simp only [← hG] at h
    have e1 : ∑ j, lam k j * G k j + ∑ j, (ls j - lam k j) * G k j -
        ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar =
        ∑ j, ls j * (G k j - B j) +
          ∑ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0 :=
      Finset.sum_eq_zero fun j _ => hcs j
    linarith
  -- one projected step: 2α λ(B - G) ≤ λ² - λ'² + α² (G - B)²
  have hcoord : ∀ k j, 2 * α * (lam k j * (B j - G k j)) ≤
      lam k j ^ 2 - lam (k + 1) j ^ 2 + α ^ 2 * (G k j - B j) ^ 2 := by
    intro k j
    have hsq : lam (k + 1) j ^ 2 ≤ (lam k j + α * (G k j - B j)) ^ 2 := by
      rw [hstep k j, ← hG]
      rcases le_total 0 (lam k j + α * (G k j - B j)) with hu | hu
      · rw [max_eq_right hu]
      · rw [max_eq_left hu]; nlinarith [sq_nonneg (lam k j + α * (G k j - B j))]
    nlinarith
  have htel : ∀ n : ℕ, 2 * α * ∑ k ∈ Finset.range n, (Φ (xs (lam k)) - Φ xstar) +
      ∑ j, lam n j ^ 2 ≤ ∑ j, lam 0 j ^ 2 +
        α ^ 2 * ∑ k ∈ Finset.range n, ∑ j, (G k j - B j) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (hk n) (by linarith : (0 : ℝ) ≤ 2 * α)
      have h2 : 2 * α * ∑ j, lam n j * (B j - G n j) ≤
          ∑ j, lam n j ^ 2 - ∑ j, lam (n + 1) j ^ 2 + α ^ 2 * ∑ j, (G n j - B j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hcoord n j
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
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
  -- price telescoping: α ∑_{k<n} (G^k_j - B_j) ≤ λ^n_j - λ^0_j
  have hptel : ∀ n j, α * ∑ k ∈ Finset.range n, (G k j - B j) ≤ lam n j - lam 0 j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, hstep n j, ← hG]
      have := le_max_right 0 (lam n j + α * (G n j - B j))
      linarith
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
  intro n
  constructor
  · -- lower bound
    have hsum : -∑ j, ls j * (α * ∑ k ∈ Finset.range n, (G k j - B j)) ≤
        α * ∑ k ∈ Finset.range n, (Φ (xs (lam k)) - Φ xstar) := by
      have e : ∑ j, ls j * (α * ∑ k ∈ Finset.range n, (G k j - B j)) =
          α * ∑ k ∈ Finset.range n, ∑ j, ls j * (G k j - B j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e, ← mul_neg, ← Finset.sum_neg_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hlow k) hα.le
    have hcmp : ∑ j, ls j * (α * ∑ k ∈ Finset.range n, (G k j - B j)) ≤
        ∑ j, ls j * (2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2)) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ((hptel n j).trans (hbound n j)) (hls j)
    rw [← Finset.sum_mul] at hcmp
    nlinarith
  · -- upper bound
    have hT := htel n
    have hlamn : 0 ≤ ∑ j, lam n j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [hG] at hT
    linarith
