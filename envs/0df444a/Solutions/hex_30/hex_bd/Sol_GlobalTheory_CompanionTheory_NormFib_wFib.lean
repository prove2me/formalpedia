-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormFib.wFib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:08.667699+00:00
-- url     : https://prove2.me/submissions/45dfffaa-0eee-4802-a1da-9b2e42c3b9b5

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
import Theorems.hex_43.hex_62.Thm_GlobalTheory_CompanionTheory_NormFib_exists_map_eq_smul_restrict
import Theorems.hex_56.hex_59.Thm_GlobalTheory_CompanionTheory_NormFib_fibProp_of_map
import Theorems.hex_96.hex_31.Thm_GlobalTheory_CompanionTheory_NormModulus_valuativeExtension_of_continuous
import Theorems.hex_af.hex_3c.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_isOpen_range_normUnits
import Theorems.hex_13.hex_48.Thm_GroundTheory_LocalField_isOpen_range_normUnits
import Theorems.hex_7c.hex_49.Thm_GroundTheory_LocalField_isProperMap_normUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormFib
namespace GlobalTheory.CompanionTheory.NormFib
theorem _root_.solution : Ad3.K.GL2LocalData.WFib := by
  intro F _ _ _ _ _ _ _ χ _ _ E _ _ _ _ _ _ _ hd hc σ _ η _
  haveI : ValuativeExtension F E := GlobalTheory.CompanionTheory.NormModulus.valuativeExtension_of_continuous hc
  haveI : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hd
  haveI : Fact (Module.finrank F E = 2) := ⟨hd⟩
  haveI : Algebra.IsSeparable F E := inferInstance
  have hO : IsOpen ((normUnits F E).range : Set Fˣ) :=
    GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.isOpen_range_normUnits (K := F) (E := E)
  obtain ⟨c, hc0, hmap⟩ := exists_map_eq_smul_restrict (normUnits F E)
    (isProperMap_normUnits F E) hO (multHaar E) (multHaar F)
  exact ⟨c, by exact_mod_cast hc0, fibProp_of_map hO hc0 hmap⟩
end GlobalTheory.CompanionTheory.NormFib
