-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_affine_market_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:41:45.235214+00:00
-- url     : https://prove2.me/submissions/e903e729-82a9-4623-8122-5b17f1ff95bc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_5c.hex_b9.Thm_CarbonPricingTraffic_theorem_3_4_market_equilibrium
import Theorems.hex_73.hex_eb.Thm_CarbonPricingTraffic_section_3_2_affine_smooth

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (A : J → N.Path → N.Path → ℝ) (hsym : ∀ j i k, A j i k = A j k i)
    (hpsd : ∀ j, ∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A j i k * v k) (b : J → N.Flow)
    (hb : ∀ j ip, 0 ≤ b j ip) (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A j ip k * x k + b j ip)
    (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (fun j x ip => ∑ k, A j ip k * x k + b j ip) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
      ∃ x ∈ N.WE τ (fun j x ip => ∑ k, A j ip k * x k + b j ip) price,
        N.Respects (fun j x ip => ∑ k, A j ip k * x k + b j ip) (fun j => 4 / 3 * B j) x ∧
        ∀ j, price j * (Inst.totalExt (fun j x ip => ∑ k, A j ip k * x k + b j ip) j x -
          4 / 3 * B j) = 0 := by
  have hsm : ∀ j, IsSmooth N (fun x ip => ∑ k, A j ip k * x k + b j ip) 1 (1 / 4) := fun j =>
    (section_3_2_affine_smooth N (A j) (hsym j) (hpsd j) (b j) (hb j) (hg j)).1
  have hcont : ∀ j, ContinuousOn (fun x : N.Flow => fun ip => ∑ k, A j ip k * x k + b j ip)
      N.feasible := fun j =>
    Continuous.continuousOn (continuous_pi fun ip =>
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).add
        continuous_const)
  obtain ⟨p, hp, x, hx, hr, hs⟩ := theorem_3_4_market_equilibrium N τ hτ _ hcont
    (fun _ => 1) (fun _ => 1 / 4) hsm B hB
  have heq : ∀ j, (1 : ℝ) / (1 - 1 / 4) * B j = 4 / 3 * B j := fun j => by norm_num
  refine ⟨p, hp, x, hx, fun j => ?_, fun j => ?_⟩
  · have := hr j; simp only [heq] at this; exact this
  · have := hs j; simp only [heq] at this; exact this
