-- Prove2me | solution 1 for FiniteEnergyPlane.sobolevNorm_one_le_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T20:16:24.543393+00:00
-- url     : https://prove2.me/submissions/0d344eb7-2ef8-4b13-88f2-a82ca3613770

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

theorem sobolevNorm_one_le_of_norm_le_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C := by
  set T : ℝ≥0∞ := volume U ^ p.toReal⁻¹ * ENNReal.ofReal B with hT
  have hTt : T ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hUf)
      ENNReal.ofReal_ne_top
  refine ⟨(T + T).toNNReal, fun u hu => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hTt, hTt⟩)]
  have hb : ∀ j : ℕ, j ≤ 1 → eLpNorm (iteratedFDeriv ℝ j u) p (volume.restrict U) ≤ T := by
    intro j hj
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict U) (p := p)
      (f := iteratedFDeriv ℝ j u) (C := B) (ae_restrict_of_forall_mem hU fun z hz => by
        interval_cases j
        · rw [norm_iteratedFDeriv_zero]; exact (hu z hz).1
        · rw [norm_iteratedFDeriv_one]; exact (hu z hz).2)
    rwa [Measure.restrict_apply_univ] at h
  simp only [DbarRegularity.sobolevNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact add_le_add (hb 0 (by norm_num)) (hb 1 le_rfl)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C :=
  sobolevNorm_one_le_of_norm_le_aux p U hU hUf B
