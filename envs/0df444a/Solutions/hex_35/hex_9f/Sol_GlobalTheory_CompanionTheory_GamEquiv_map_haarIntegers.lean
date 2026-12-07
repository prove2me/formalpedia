-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.map_haarIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:02.556085+00:00
-- url     : https://prove2.me/submissions/3294ceb2-993f-4066-b767-9ade30126386

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_1a.hex_1b.Thm_GlobalTheory_CompanionTheory_GamEquiv_preimage_valBall
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero
import Theorems.hex_14.hex_6e.Thm_GroundTheory_LocalField_eq_smul_haarIntegers
import Theorems.hex_6b.hex_c1.Thm_GroundTheory_LocalField_haarIntegers_integers
import Theorems.hex_bf.hex_40.Thm_GroundTheory_LocalField_measurableSet_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable (φ : F ≃+* F') (h1 : Continuous φ) (h2 : Continuous φ.symm)
include h1 h2
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F']
namespace GlobalTheory.CompanionTheory.GamEquiv
theorem _root_.solution : Measure.map φ (haarIntegers F) = haarIntegers F' := by
  let e : F ≃ₜ+ F' := { φ.toAddEquiv with continuous_toFun := h1, continuous_invFun := h2 }
  have : (Measure.map e (haarIntegers F)).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have h : (Measure.map φ (haarIntegers F)).IsAddHaarMeasure := this
  have h3 := eq_smul_haarIntegers (Measure.map φ (haarIntegers F))
  rw [← coe_valBall_zero, Measure.map_apply h1.measurable (measurableSet_valBall 0),
    preimage_valBall φ h1 h2, coe_valBall_zero, haarIntegers_integers, one_smul] at h3
  exact h3
end GlobalTheory.CompanionTheory.GamEquiv
