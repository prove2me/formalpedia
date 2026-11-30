-- Prove2me | solution 1 for GlobalTheory.MeanDual.measurePreserving_of_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:41.507557+00:00
-- url     : https://prove2.me/submissions/705bffd8-d723-4642-a1c1-ea7f5978ea8e

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
namespace GlobalTheory.MeanDual
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (U : Set V) (hU : MeasurableSet U)
    (φ : V → V) (hφ : Measurable φ) (φ' : V → V →L[ℝ] V) (hd : ∀ x ∈ U, HasFDerivAt φ (φ' x) x)
    (hi : Set.InjOn φ U) (him : φ '' U = U) (ρ : V → ENNReal)
    (hρ : ∀ x ∈ U, ENNReal.ofReal |(φ' x).det| * ρ (φ x) = ρ x) :
    MeasurePreserving φ ((μ.withDensity ρ).restrict U) ((μ.withDensity ρ).restrict U) := by
  refine ⟨hφ, Measure.ext fun s hs => ?_⟩
  have h1 : MeasurableSet (φ ⁻¹' s ∩ U) := (hφ hs).inter hU
  rw [Measure.map_apply hφ hs, Measure.restrict_apply (hφ hs), Measure.restrict_apply hs,
    withDensity_apply _ h1, withDensity_apply _ (hs.inter hU)]
  have h2 : s ∩ U = φ '' (φ ⁻¹' s ∩ U) := by rw [Set.image_preimage_inter, him]
  rw [h2, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ h1
    (fun x hx => (hd x hx.2).hasFDerivWithinAt) (hi.mono Set.inter_subset_right)]
  exact setLIntegral_congr_fun h1 fun x hx => (hρ x hx.2).symm
end GlobalTheory.MeanDual
