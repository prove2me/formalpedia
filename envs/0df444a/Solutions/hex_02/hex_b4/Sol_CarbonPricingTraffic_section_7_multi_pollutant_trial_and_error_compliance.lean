-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_compliance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:52:53.476687+00:00
-- url     : https://prove2.me/submissions/5a405ed5-2fdc-4723-bb46-219131632072

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible
import Theorems.hex_10.hex_3b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ xstar ∈ N.feasible, N.Respects (Inst.constExt g) B xstar ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by
  obtain ⟨ls, hls, xstar, hxstar, hresp, hcs⟩ :=
    section_5_3_market_equilibrium_feasible N τ hτ g B hfeas
  have hcs' : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0 := by
    intro j; have := hcs j; linarith
  obtain ⟨-, hconv⟩ := section_7_multi_pollutant_trial_and_error N τ μ hμ hsm g B α hα xs hxs
    ls hls xstar hxstar hresp hcs' lam h0 hstep
  have hE := hconv hαC
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2
  have hG : ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
      Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by
    intro j
    set Kj := ∑ ip, g j ip ^ 2
    have hdiff : ∀ k, Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
        Inst.totalExt (Inst.constExt g) j xstar = ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
      intro k
      simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
    have hsq : Filter.Tendsto (fun k => (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
        Inst.totalExt (Inst.constExt g) j xstar) ^ 2) Filter.atTop (nhds 0) := by
      have hlim : Filter.Tendsto (fun k => Kj * E k) Filter.atTop (nhds 0) := by
        simpa using hE.const_mul Kj
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hlim
      rw [hdiff k]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have habs : Filter.Tendsto (fun k => |Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
        Inst.totalExt (Inst.constExt g) j xstar|) Filter.atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at this
      refine this.congr fun k => ?_
      simp [Function.comp, Real.sqrt_sq_eq_abs]
    have h0' : Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
        Inst.totalExt (Inst.constExt g) j xstar) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le) habs
    have := h0'.add_const (Inst.totalExt (Inst.constExt g) j xstar)
    simpa using this
  refine ⟨xstar, hxstar.1, hresp, hE, hG, fun ε hε => ?_⟩
  rw [Filter.eventually_all]
  intro j
  have hlt : Inst.totalExt (Inst.constExt g) j xstar < B j + ε := by
    have := hresp j; linarith
  exact ((hG j).eventually (gt_mem_nhds hlt)).mono fun k hk => hk.le
