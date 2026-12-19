-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_revenue_convergence_of_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:31:02.49653+00:00
-- url     : https://prove2.me/submissions/d6dfc646-e7d4-4d98-8e24-27cc02f18a8f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_79.hex_bc.Thm_CarbonPricingTraffic_section_7_flow_emission_convergence_of_price_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (lam : ℕ → J → ℝ) (x : ℕ → N.Flow) (hx : ∀ k, x k ∈ N.WE τ (Inst.constExt g0) (lam k))
    (hlam : Filter.Tendsto lam Filter.atTop (nhds ls)) :
    Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g0) j (x k)) Filter.atTop
      (nhds (∑ j, ls j * Inst.totalExt (Inst.constExt g0) j xstar)) ∧
    ((∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g0) j xstar) = 0) →
      Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g0) j (x k)) Filter.atTop
        (nhds (∑ j, ls j * B j))) := by
  have hbr := section_7_flow_emission_convergence_of_price_convergence N τ μ hμ hsm g0 ls xstar
    hxstar lam x hx hlam
  have hR : Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g0) j (x k))
      Filter.atTop (nhds (∑ j, ls j * Inst.totalExt (Inst.constExt g0) j xstar)) :=
    tendsto_finsetSum Finset.univ fun j _ => ((tendsto_pi_nhds.mp hlam j)).mul (hbr.2.2 j)
  refine ⟨hR, fun hcs => ?_⟩
  have hlim : ∑ j, ls j * Inst.totalExt (Inst.constExt g0) j xstar = ∑ j, ls j * B j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hcs j
    linarith [show ls j * B j - ls j * Inst.totalExt (Inst.constExt g0) j xstar = 0 by rw [← this]; ring]
  rw [← hlim]
  exact hR
