-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_duality_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:18:06.600884+00:00
-- url     : https://prove2.me/submissions/a0827252-1e01-42af-b2ac-cb64992e4f85

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function
import Theorems.hex_c8.hex_9f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_dual_gap_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, 2 * α k * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ψ ls = Φ xstar ∧ (∀ m : J → ℝ, (∀ j, 0 ≤ m j) → ψ m ≤ Φ xstar) ∧
    ∀ n : ℕ, 0 ≤ Φ xstar - ψ (lam n) ∧
      (∑ k ∈ Finset.range n, α k) * (Φ xstar - ψ (lam n)) ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j) / 2 := by
  intro ψ
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  have hv := hsup ls hls xstar hxstar
  -- strong duality at the market equilibrium
  have hstrong : ψ ls = Φ xstar := by
    have e : ψ ls = Φ xstar + ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar -
        ∑ j, ls j * B j := by
      rw [← hv.1]
    have e2 : ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar - ∑ j, ls j * B j =
        -∑ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0 :=
      Finset.sum_eq_zero fun j _ => hcs j
    linarith
  -- weak duality: every nonnegative price vector gives a lower bound
  have hweak : ∀ m : J → ℝ, (∀ j, 0 ≤ m j) → ψ m ≤ Φ xstar := by
    intro m hm
    have h := hv.2 m
    have e : ψ m = sInf ((fun y => Φ y + ∑ j, m j * Inst.totalExt (Inst.constExt g) j y) ''
        N.feasible) - ∑ j, m j * B j := rfl
    have e2 : ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar +
        ∑ j, (m j - ls j) * Inst.totalExt (Inst.constExt g) j xstar - ∑ j, m j * B j =
        ∑ j, m j * (Inst.totalExt (Inst.constExt g) j xstar - B j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ j, m j * (Inst.totalExt (Inst.constExt g) j xstar - B j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hm j) (by linarith [hB j])
    rw [hv.1] at h
    linarith
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  obtain ⟨-, hrate⟩ := section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_dual_gap_rate N τ μ hμ hsm Φ hΦ g B w hw
    xs hxs α hα hαC lam h0 hstep
  refine ⟨hstrong, hweak, fun n => ⟨?_, ?_⟩⟩
  · have := hweak (lam n) (hnn n)
    linarith
  · have h : (∑ k ∈ Finset.range n, α k) * (ψ ls - ψ (lam n)) ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j) / 2 := hrate ls hls n
    rw [hstrong] at h
    exact h
