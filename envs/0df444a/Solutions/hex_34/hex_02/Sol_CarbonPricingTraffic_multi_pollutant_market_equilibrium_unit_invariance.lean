-- Prove2me | solution 1 for CarbonPricingTraffic.multi_pollutant_market_equilibrium_unit_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:47:54.746108+00:00
-- url     : https://prove2.me/submissions/55a7fd3b-e81a-4e8b-8b01-e6fe37a6fcf3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Path → ℝ) (B : J → ℝ) (s : J → ℝ) (hs : ∀ j, 0 < s j)
    (l : J → ℝ) (x : N.Flow) :
    (((∀ j, 0 ≤ l j / s j) ∧
      x ∈ N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) ∧
      N.Respects (Inst.constExt (fun j ip => s j * g j ip)) (fun j => s j * B j) x ∧
      ∀ j, l j / s j * (Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x - s j * B j) = 0) ↔
    ((∀ j, 0 ≤ l j) ∧ x ∈ N.WE τ (Inst.constExt g) l ∧ N.Respects (Inst.constExt g) B x ∧
      ∀ j, l j * (Inst.totalExt (Inst.constExt g) j x - B j) = 0)) ∧
    ∀ lo hi : J → ℝ,
    (((∀ j, lo j / s j ≤ l j / s j ∧ l j / s j ≤ hi j / s j) ∧
      x ∈ N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) ∧
      (∀ j, lo j / s j < l j / s j →
        s j * B j ≤ Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x) ∧
      (∀ j, l j / s j < hi j / s j →
        Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x ≤ s j * B j)) ↔
    ((∀ j, lo j ≤ l j ∧ l j ≤ hi j) ∧ x ∈ N.WE τ (Inst.constExt g) l ∧
      (∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x) ∧
      (∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j))) := by
  have hsne : ∀ j, s j ≠ 0 := fun j => (hs j).ne'
  obtain ⟨hWE, hG⟩ := price_unit_rescaling_invariance N τ g s hsne l
  have hnn : ∀ j, 0 ≤ l j / s j ↔ 0 ≤ l j := fun j => by
    constructor
    · intro h; have := mul_nonneg h (hs j).le; rwa [div_mul_cancel₀ _ (hsne j)] at this
    · intro h; exact div_nonneg h (hs j).le
  have hresp : N.Respects (Inst.constExt (fun j ip => s j * g j ip)) (fun j => s j * B j) x ↔
      N.Respects (Inst.constExt g) B x := by
    simp only [Inst.Respects, hG]
    exact forall_congr' fun j => mul_le_mul_iff_of_pos_left (hs j)
  have hcs : ∀ j, l j / s j * (Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x - s j * B j) =
      l j * (Inst.totalExt (Inst.constExt g) j x - B j) := fun j => by
    rw [hG]; field_simp [hsne j]
  refine ⟨?_, fun lo hi => ?_⟩
  · rw [hWE, hresp]
    simp only [hcs, hnn]
  · rw [hWE]
    simp only [hG, div_le_div_iff_of_pos_right (hs _), div_lt_div_iff_of_pos_right (hs _),
      mul_le_mul_iff_of_pos_left (hs _)]
