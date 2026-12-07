-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.integral_mul_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:59.229862+00:00
-- url     : https://prove2.me/submissions/e052267e-cf3b-4259-a615-8a9d667f7508

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
import Theorems.hex_8b.hex_2d.Thm_GlobalTheory_CompanionTheory_RankinUnfold_pp_nonneg
import Theorems.hex_db.hex_f1.Thm_GlobalTheory_CompanionTheory_RankinUnfold_continuous_pp
import Theorems.hex_ce.hex_20.Thm_GlobalTheory_CompanionTheory_RankinUnfold_ofReal_pp_le
import Theorems.hex_e9.hex_5e.Thm_GlobalTheory_CompanionTheory_RankinUnfold_mul_eq_parts
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution (a b : Ω → ℂ) (m : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω)
    (hfin : ∫⁻ ω, ‖a ω‖ₑ * ‖b ω‖ₑ * ENNReal.ofReal (m ω) ∂ρ < ∞) :
    ∫ ω, a ω * b ω * (m ω : ℂ) ∂ρ = ∑ k, ∑ j, uu k * uu j *
      (((∫⁻ ω, ENNReal.ofReal (pp k (a ω)) * ENNReal.ofReal (pp j (b ω)) *
        ENNReal.ofReal (m ω) ∂ρ).toReal : ℝ) : ℂ) := by
  have hmeas : ∀ k j, Measurable fun ω => pp k (a ω) * pp j (b ω) * m ω := fun k j =>
    (((continuous_pp k).measurable.comp ha).mul ((continuous_pp j).measurable.comp hb)).mul hm
  have hnn : ∀ k j ω, 0 ≤ pp k (a ω) * pp j (b ω) * m ω := fun k j ω =>
    mul_nonneg (mul_nonneg (pp_nonneg _ _) (pp_nonneg _ _)) (hm0 ω)
  have hof : ∀ k j ω, ENNReal.ofReal (pp k (a ω) * pp j (b ω) * m ω) =
      ENNReal.ofReal (pp k (a ω)) * ENNReal.ofReal (pp j (b ω)) * ENNReal.ofReal (m ω) := by
    intro k j ω
    rw [ENNReal.ofReal_mul (mul_nonneg (pp_nonneg _ _) (pp_nonneg _ _)),
      ENNReal.ofReal_mul (pp_nonneg _ _)]
  have hint : ∀ k j, Integrable (fun ω => pp k (a ω) * pp j (b ω) * m ω) ρ := by
    intro k j
    refine ⟨(hmeas k j).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hfin
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hnn k j ω), hof]
    gcongr
    · exact ofReal_pp_le _ _
    · exact ofReal_pp_le _ _
  have hintC : ∀ k j, Integrable
      (fun ω => uu k * uu j * ((pp k (a ω) * pp j (b ω) * m ω : ℝ) : ℂ)) ρ :=
    fun k j => ((hint k j).ofReal).const_mul _
  have e : ∫ ω, a ω * b ω * (m ω : ℂ) ∂ρ = ∫ ω, ∑ k, ∑ j, uu k * uu j *
      ((pp k (a ω) * pp j (b ω) * m ω : ℝ) : ℂ) ∂ρ :=
    integral_congr_ae (Eventually.of_forall fun ω => mul_eq_parts _ _ _)
  rw [e, integral_finset_sum _ fun k _ => integrable_finset_sum _ fun j _ => hintC k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ fun j _ => hintC k j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_complex_ofReal,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn k j))
      (hmeas k j).aestronglyMeasurable]
  simp_rw [hof]
end GlobalTheory.CompanionTheory.RankinUnfold
