-- Prove2me | solution 1 for GlobalTheory.TorusFourier.partialCoeff_spec_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:42.20421+00:00
-- url     : https://prove2.me/submissions/d47eb928-2879-4688-b909-97da2a0a8454

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_TorusFourier_coeff_eq_zero_of_period
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_TorusFourier_countable_toAddSubgroup
import Theorems.hex_9d.hex_51.Thm_GlobalTheory_TorusFourier_exists_bound
import Theorems.hex_0f.hex_b2.Thm_GlobalTheory_TorusFourier_eq_zero_iff
import Theorems.hex_16.hex_72.Thm_GlobalTheory_TorusFourier_continuous_partialCoeff
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_TorusFourier_partialCoeff_add_period
import Theorems.hex_e7.hex_05.Thm_GlobalTheory_TorusFourier_coeff_partialCoeff
import Theorems.hex_8a.hex_b3.Thm_GlobalTheory_TorusFourier_partialCoeff_eq_zero_iff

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
open Classical
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x) :
    (∀ ν : W₁ →ₗ[ℝ] ℝ, (∀ l ∈ L₁, ∃ k : ℤ, ν l = k) →
      Continuous (partialCoeff μ₁ D₁ j f ν) ∧
      (∀ l ∈ L, ∀ b, partialCoeff μ₁ D₁ j f ν (b + l) = partialCoeff μ₁ D₁ j f ν b) ∧
      (∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) →
        coeff μ D (partialCoeff μ₁ D₁ j f ν) χ = if χ ∘ₗ j = ν then coeff μ D f χ else 0) ∧
      (partialCoeff μ₁ D₁ j f ν = 0 ↔
        ∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → χ ∘ₗ j = ν → coeff μ D f χ = 0)) ∧
    (∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → (¬ ∀ l ∈ L₁, ∃ k : ℤ, χ (j l) = k) →
      coeff μ D f χ = 0) ∧
    (f = 0 ↔ ∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → coeff μ D f χ = 0) := by
  haveI := countable_toAddSubgroup L
  obtain ⟨C, hC⟩ := exists_bound L hc hf
  refine ⟨fun ν hν => ⟨continuous_partialCoeff h1 j hc hC ν,
    fun l hl b => partialCoeff_add_period D₁ j ν (hf l hl) b,
    fun χ hχ => coeff_partialCoeff L hD hD₁ h0 h1 j hc hf hf₁ hν hχ,
    partialCoeff_eq_zero_iff L hD hD₁ h0 h1 j hc hf hf₁ hν⟩, fun χ hχ hi => ?_,
    eq_zero_iff L hD hc hf⟩
  push Not at hi
  obtain ⟨l, hl, hk⟩ := hi
  exact coeff_eq_zero_of_period (Γ := L.toAddSubgroup) hD hf hχ (hf₁ l hl) fun ⟨k, h⟩ => hk k h
end GlobalTheory.TorusFourier
