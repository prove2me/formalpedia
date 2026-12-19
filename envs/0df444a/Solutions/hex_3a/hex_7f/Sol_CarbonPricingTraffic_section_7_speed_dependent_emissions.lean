-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_emissions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:22:48.787148+00:00
-- url     : https://prove2.me/submissions/3589d5f3-c71c-4cb0-a023-f3d6239435d5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (ℓ : N.Path → ℝ)
    (a c lam : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    N.WE τ g (fun _ => lam) = N.WE1 τ ℓ (lam * a / (1 + lam * c)) ∧
    (a = 0 → N.WE τ g (fun _ => lam) = N.WE τ g (fun _ => 0)) ∧
    (∀ lam', lam ≤ lam' → lam * a / (1 + lam * c) ≤ lam' * a / (1 + lam' * c)) ∧
    (0 < c → lam * a / (1 + lam * c) ≤ a / c) := by
  intro g
  have hWE : ∀ m : ℝ, 0 ≤ m → N.WE τ g (fun _ => m) = N.WE1 τ ℓ (m * a / (1 + m * c)) := by
    intro m hm
    have hk : 0 < 1 + m * c := by positivity
    ext x
    simp only [Inst.WE1, Inst.WE, Inst.IsWardrop, Set.mem_setOf_eq, Inst.pricedCost, Inst.single,
      g, Finset.univ_unique, Finset.sum_singleton]
    have key : ∀ ip, τ x ip + m * (a * ℓ ip + c * τ x ip) =
        (1 + m * c) * (τ x ip + m * a / (1 + m * c) * ℓ ip) := by
      intro ip; field_simp; ring
    refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun p => forall_congr' fun q =>
      imp_congr_right fun _ => ?_)
    rw [key, key]
    exact ⟨fun h => le_of_mul_le_mul_left h hk, fun h => mul_le_mul_of_nonneg_left h hk.le⟩
  refine ⟨hWE lam hlam, fun h0 => ?_, fun lam' hl => ?_, fun hc0 => ?_⟩
  · rw [hWE lam hlam, hWE 0 le_rfl, h0]; simp
  · have h1 : 0 < 1 + lam * c := by positivity
    have h2 : 0 < 1 + lam' * c := by nlinarith
    rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_nonneg ha (sub_nonneg.2 hl)]
  · have h1 : 0 < 1 + lam * c := by positivity
    rw [div_le_div_iff₀ h1 hc0]
    nlinarith [mul_nonneg ha hc, mul_nonneg (mul_nonneg ha hc) hlam]
