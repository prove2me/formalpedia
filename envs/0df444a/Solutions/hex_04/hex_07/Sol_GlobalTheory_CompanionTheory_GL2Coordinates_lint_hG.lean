-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.lint_hG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:28.272206+00:00
-- url     : https://prove2.me/submissions/f948d3a6-1235-4ea9-9f75-bec9b41cab84

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_f9.hex_ee.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_measurable_dens
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_Hf_zero
import Theorems.hex_07.hex_3f.Thm_GroundTheory_Automorphic_Measures_haarGL_eq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_02.hex_dd.Thm_GroundTheory_LocalField_distribHaarChar_eq_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution (ψ : AddChar F Circle) (f : GL (Fin 2) F → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂LFS.hG ψ = ∫⁻ x, Hf f x ∂(Measure.pi fun _ : Fin 2 × Fin 2 => selfDualMeasure ψ) := by
  have he := (Measures.glChart F 2).measurableEmbedding
  have hd : (fun g : GL (Fin 2) F =>
      (((distribHaarChar F (Matrix.GeneralLinearGroup.det g) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞)) = dens := by
    funext g
    rw [dens, distribHaarChar_eq_modulus, Matrix.GeneralLinearGroup.val_det_apply]
  rw [LFS.hG, Measures.haarGL_eq, hd, lintegral_withDensity_eq_lintegral_mul _ measurable_dens hf]
  have h1 : ∀ g, ((dens : GL (Fin 2) F → ℝ≥0∞) * f) g = Hf f ((Measures.glChart F 2).toFun g) := fun g =>
    (he.injective.extend_apply _ _ g).symm
  rw [lintegral_congr h1]
  change ∫⁻ g, Hf f ((Measures.glChart F 2).toFun g)
    ∂((Measure.pi fun _ : Fin 2 × Fin 2 => selfDualMeasure ψ).comap (Measures.glChart F 2).toFun) = _
  rw [← he.lintegral_map, he.map_comap, ← lintegral_indicator he.measurableSet_range]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Set.range (Measures.glChart F 2).toFun
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Hf_zero f hx]
end GlobalTheory.CompanionTheory.GL2Coordinates
