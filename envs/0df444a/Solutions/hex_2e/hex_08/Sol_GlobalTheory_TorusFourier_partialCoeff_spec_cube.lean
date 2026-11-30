-- Prove2me | solution 1 for GlobalTheory.TorusFourier.partialCoeff_spec_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:07:51.806511+00:00
-- url     : https://prove2.me/submissions/330f2d05-ac09-42e4-8e6a-2fb9d31675f7

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_TorusFourier_periodic_span
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorusFourier_integral_span_iff
import Theorems.hex_24.hex_7d.Thm_GlobalTheory_TorusFourier_coeff_eq_cubeCoeff
import Theorems.hex_3f.hex_c9.Thm_GlobalTheory_TorusFourier_partialCoeff_spec_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
omit [MeasurableSpace W] [BorelSpace W]
open Classical
namespace GlobalTheory.TorusFourier
theorem _root_.solution {ι : Type*} [Fintype ι] (ω : Basis ι ℝ W)
    {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ i x, f (x + ω i) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x) :
    (∀ ν : W₁ →ₗ[ℝ] ℝ, (∀ l ∈ L₁, ∃ k : ℤ, ν l = k) →
      Continuous (partialCoeff μ₁ D₁ j f ν) ∧
      (∀ i b, partialCoeff μ₁ D₁ j f ν (b + ω i) = partialCoeff μ₁ D₁ j f ν b) ∧
      (∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) →
        cubeCoeff ω (partialCoeff μ₁ D₁ j f ν) χ = if χ ∘ₗ j = ν then cubeCoeff ω f χ else 0) ∧
      (partialCoeff μ₁ D₁ j f ν = 0 ↔
        ∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) → χ ∘ₗ j = ν → cubeCoeff ω f χ = 0)) ∧
    (∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) → (¬ ∀ l ∈ L₁, ∃ k : ℤ, χ (j l) = k) →
      cubeCoeff ω f χ = 0) ∧
    (f = 0 ↔ ∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) → cubeCoeff ω f χ = 0) := by
  borelize W
  have hD := ZSpan.isAddFundamentalDomain ω (Measure.addHaar : Measure W)
  have hf' := periodic_span ω hf
  obtain ⟨H₁, H₂, H₃⟩ := partialCoeff_spec_map _ hD hD₁ h0 h1 j hc hf' hf₁
  have e : ∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) →
      coeff Measure.addHaar (ZSpan.fundamentalDomain ω) f χ = cubeCoeff ω f χ := fun χ hχ =>
    coeff_eq_cubeCoeff ω hD hf' ((integral_span_iff ω χ).2 hχ)
  simp only [integral_span_iff] at H₁ H₂ H₃
  refine ⟨fun ν hν => ?_, fun χ hχ hi => e χ hχ ▸ H₂ χ hχ hi, ?_⟩
  · obtain ⟨a, b, c, d⟩ := H₁ ν hν
    refine ⟨a, fun i => b _ (Submodule.subset_span ⟨i, rfl⟩), fun χ hχ => ?_, ?_⟩
    · rw [← e χ hχ, ← c χ hχ, coeff_eq_cubeCoeff ω hD b ((integral_span_iff ω χ).2 hχ)]
    · rw [d]
      exact forall_congr' fun χ => forall_congr' fun hχ => by rw [e χ hχ]
  · rw [H₃]
    exact forall_congr' fun χ => forall_congr' fun hχ => by rw [e χ hχ]
end GlobalTheory.TorusFourier
