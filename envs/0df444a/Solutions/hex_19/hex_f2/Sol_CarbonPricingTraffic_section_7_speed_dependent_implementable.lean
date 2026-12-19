-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_implementable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:05:13.235764+00:00
-- url     : https://prove2.me/submissions/d1f05824-a91c-46cf-b759-a3e24b479ba3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_3a.hex_7f.Thm_CarbonPricingTraffic_section_7_speed_dependent_emissions

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (ℓ : N.Path → ℝ)
    (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    (∀ μ : ℝ, 0 ≤ μ → c * μ < a →
      0 ≤ μ / (a - c * μ) ∧ N.WE τ g (fun _ => μ / (a - c * μ)) = N.WE1 τ ℓ μ) ∧
    (∀ x : N.Flow, (∃ lam : ℝ, 0 ≤ lam ∧ x ∈ N.WE τ g (fun _ => lam)) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ c * μ < a ∧ x ∈ N.WE1 τ ℓ μ) := by
  intro g
  have red := fun lam (hlam : (0:ℝ) ≤ lam) =>
    (section_7_speed_dependent_emissions N τ ℓ a c lam ha.le hc hlam).1
  have part1 : ∀ μ : ℝ, 0 ≤ μ → c * μ < a →
      0 ≤ μ / (a - c * μ) ∧ N.WE τ g (fun _ => μ / (a - c * μ)) = N.WE1 τ ℓ μ := by
    intro μ hμ hcμ
    have hpos : 0 < a - c * μ := by linarith
    have hl : 0 ≤ μ / (a - c * μ) := div_nonneg hμ hpos.le
    refine ⟨hl, ?_⟩
    rw [red _ hl]
    congr 1
    have hne : a - c * μ ≠ 0 := hpos.ne'
    have hane : a ≠ 0 := ha.ne'
    have h1 : 1 + μ / (a - c * μ) * c = a / (a - c * μ) := by
      rw [div_mul_eq_mul_div, one_add_div hne]; congr 1; ring
    rw [h1, div_mul_eq_mul_div, div_div_div_cancel_right₀ hne, mul_div_assoc, div_self hane,
      mul_one]
  refine ⟨part1, fun x => ⟨fun ⟨lam, hlam, hx⟩ => ?_, fun ⟨μ, hμ, hcμ, hx⟩ => ?_⟩⟩
  · rw [red lam hlam] at hx
    have hk : 0 < 1 + lam * c := by positivity
    refine ⟨lam * a / (1 + lam * c), div_nonneg (mul_nonneg hlam ha.le) hk.le, ?_, hx⟩
    rw [mul_div_assoc', div_lt_iff₀ hk]
    nlinarith
  · exact ⟨μ / (a - c * μ), (part1 μ hμ hcμ).1, (part1 μ hμ hcμ).2 ▸ hx⟩
