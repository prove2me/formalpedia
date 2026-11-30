-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_partialCoeff_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:00:12.181189+00:00
-- url     : https://prove2.me/submissions/38441a1e-3d8b-4137-ac9d-f4ab25879cd2

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_4c.hex_16.Thm_GlobalTheory_TorusFourier_eNeg_add_left
import Theorems.hex_49.hex_f1.Thm_GlobalTheory_TorusFourier_eNeg_comp
import Theorems.hex_63.hex_83.Thm_GlobalTheory_TorusFourier_norm_eNeg
import Theorems.hex_82.hex_b3.Thm_GlobalTheory_TorusFourier_continuous_eNeg
import Theorems.hex_1a.hex_7b.Thm_GlobalTheory_TorusFourier_coeff_translate
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_TorusFourier_countable_toAddSubgroup
import Theorems.hex_9d.hex_51.Thm_GlobalTheory_TorusFourier_exists_bound
import Theorems.hex_d6.hex_77.Thm_GlobalTheory_TorusFourier_measure_ne_zero_ne_top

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
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) {D₁ : Set W₁} (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x)
    (ν : W₁ →ₗ[ℝ] ℝ) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ L, ∃ k : ℤ, χ l = k) :
    coeff μ D (partialCoeff μ₁ D₁ j f ν) χ =
      coeff μ₁ D₁ (fun _ => 1) (ν - χ ∘ₗ j) * coeff μ D f χ := by
  haveI := countable_toAddSubgroup L
  obtain ⟨C, hC⟩ := exists_bound L hc hf
  have hj := j.continuous_of_finiteDimensional
  have hν := continuous_eNeg ν
  have hχc := continuous_eNeg χ
  haveI : IsFiniteMeasure (μ₁.restrict D₁) := isFiniteMeasure_restrict.2 h1
  haveI : IsFiniteMeasure (μ.restrict D) :=
    isFiniteMeasure_restrict.2 (measure_ne_zero_ne_top L hD).2
  have hint : Integrable (Function.uncurry fun (b : W) (s : W₁) =>
      f (b + j s) * eNeg ν s * eNeg χ b) ((μ.restrict D).prod (μ₁.restrict D₁)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C
      (Filter.Eventually.of_forall fun p => ?_)
    · unfold Function.uncurry; fun_prop
    · simp only [Function.uncurry, norm_mul, norm_eNeg, mul_one]; exact hC _
  have hs : ∀ s, (μ.real D)⁻¹ • ∫ b in D, f (b + j s) * eNeg ν s * eNeg χ b ∂μ =
      eNeg (ν - χ ∘ₗ j) s * coeff μ D f χ := fun s => by
    have := coeff_translate (Γ := L.toAddSubgroup) hD hf hχ (j s)
    rw [sub_eq_add_neg, eNeg_add_left, mul_assoc, ← LinearMap.neg_comp, eNeg_comp, ← this, coeff,
      setAverage_eq, mul_smul_comm, ← integral_const_mul]
    congr 2
    ext b
    ring
  calc coeff μ D (partialCoeff μ₁ D₁ j f ν) χ
      = (μ.real D)⁻¹ • ∫ b in D, (μ₁.real D₁)⁻¹ •
          ∫ s in D₁, f (b + j s) * eNeg ν s * eNeg χ b ∂μ₁ ∂μ := by
        simp only [partialCoeff, coeff, setAverage_eq, integral_mul_const, smul_mul_assoc]
    _ = (μ₁.real D₁)⁻¹ • ∫ s in D₁, (μ.real D)⁻¹ •
          ∫ b in D, f (b + j s) * eNeg ν s * eNeg χ b ∂μ ∂μ₁ := by
        rw [integral_smul, integral_smul, integral_integral_swap hint, smul_comm]
    _ = _ := by
        simp only [hs, integral_mul_const]
        simp only [coeff, setAverage_eq, one_mul, smul_mul_assoc]
end GlobalTheory.TorusFourier
