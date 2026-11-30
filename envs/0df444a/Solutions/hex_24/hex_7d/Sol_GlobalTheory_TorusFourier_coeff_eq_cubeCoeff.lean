-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_eq_cubeCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:49:06.522966+00:00
-- url     : https://prove2.me/submissions/5419e68b-3ffe-487d-926a-a82d7869263b

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_bd.hex_3d.Thm_GlobalTheory_TorusFourier_coeff_congr_domain
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_TorusFourier_countable_toAddSubgroup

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
namespace GlobalTheory.TorusFourier
theorem _root_.solution {ι : Type*} [Fintype ι] (ω : Basis ι ℝ W) {D : Set W}
    (hD : IsAddFundamentalDomain (Submodule.span ℤ (Set.range ω)) D μ) {f : W → ℂ}
    (hf : ∀ l ∈ Submodule.span ℤ (Set.range ω), ∀ x, f (x + l) = f x) {χ : W →ₗ[ℝ] ℝ}
    (hχ : ∀ l ∈ Submodule.span ℤ (Set.range ω), ∃ k : ℤ, χ l = k) :
    coeff μ D f χ = cubeCoeff ω f χ := by
  haveI := countable_toAddSubgroup (Submodule.span ℤ (Set.range ω))
  rw [coeff_congr_domain (Γ := (Submodule.span ℤ (Set.range ω)).toAddSubgroup) hD
    (ZSpan.isAddFundamentalDomain' ω μ) hf hχ]
  set φ : (ι → ℝ) ≃L[ℝ] W := ω.equivFunL.symm with hφ
  have hφa : ∀ t, φ t = ∑ i, t i • ω i := fun t => ω.equivFun_symm_apply t
  set μ' : Measure W := (volume : Measure (ι → ℝ)).map φ with hμ'
  haveI : μ'.IsAddHaarMeasure := φ.isAddHaarMeasure_map _
  have hpre : φ ⁻¹' ZSpan.fundamentalDomain ω = Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1 := by
    ext t
    have : ∀ i, ω.repr (φ t) i = t i := fun i =>
      congrFun (ω.equivFun.apply_symm_apply t) i
    simp [ZSpan.mem_fundamentalDomain, this]
  have hemb : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  have h1 : μ' (ZSpan.fundamentalDomain ω) = 1 := by
    rw [hμ', hemb.map_apply, hpre, Real.volume_pi_Ico]; simp
  have h2 : ∀ g : W → ℂ, ∫ x in ZSpan.fundamentalDomain ω, g x ∂μ' =
      ∫ t in Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1), g (φ t) := fun g => by
    rw [hμ', hemb.setIntegral_map, hpre]
    exact setIntegral_congr_set (Measure.pi_Ico_ae_eq_pi_Icc (μ := fun _ => volume))
  have h3 : μ = Measure.addHaarScalarFactor μ μ' • μ' := Measure.isAddLeftInvariant_eq_smul μ μ'
  have h4 : Measure.addHaarScalarFactor μ μ' ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ μ').ne'
  generalize Measure.addHaarScalarFactor μ μ' = c at h3 h4
  rw [coeff, setAverage_eq, h3, Measure.restrict_smul, integral_smul_nnreal_measure, h2,
    Measure.real, Measure.smul_apply, h1, cubeCoeff]
  simp only [hφa]
  rw [NNReal.smul_def, smul_smul]
  simp [h4]
end GlobalTheory.TorusFourier
