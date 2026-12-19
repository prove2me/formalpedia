-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_proportional_measurement_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:14:28.671057+00:00
-- url     : https://prove2.me/submissions/d994e4b0-de74-4130-8b3d-e5aa3bddfc7a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ab.hex_64.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_emission_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) (fun j => B j / c j) y)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * c j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = c j * Inst.totalExt (Inst.constExt g) j (xs (lam k)))
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α j * (obs k j - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, Inst.totalExt (Inst.constExt g) j xb ≤ B j / c j) ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j / c j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (c j * Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (B j / c j))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (B j))) := by
  have hcne : ∀ j, c j ≠ 0 := fun j => (hc j).ne'
  obtain ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hGt, hex, -⟩ :=
    section_7_multi_pollutant_trial_and_error_separate_steps_emission_convergence N τ hτ μ hμ hsm g
      (fun j => B j / c j) hfeas (fun j => α j * c j) (fun j => mul_pos (hα j) (hc j)) hαC
      xs hxs lam h0
      (fun k j => by rw [hstep k j, hobs k j]; congr 2; field_simp [hcne j])
  have hobsT : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
      (nhds (c j * Inst.totalExt (Inst.constExt g) j xb)) := by
    intro j
    simp only [hobs]
    exact (hGt j).const_mul (c j)
  refine ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hGt, hobsT, hex, fun j hj => ?_⟩
  have := (hex j hj).const_mul (c j)
  rw [mul_div_cancel₀ _ (hcne j)] at this
  simp only [hobs]
  exact this
