-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.residueCard_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:42:12.309969+00:00
-- url     : https://prove2.me/submissions/1fb35942-e16e-4df9-af9d-73921d7ce4d5

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_1a.hex_1b.Thm_GlobalTheory_CompanionTheory_GamEquiv_preimage_valBall
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_CompanionTheory_GamEquiv_map_haarIntegers
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_b6.hex_a6.Thm_GroundTheory_LocalField_haarIntegers_valBall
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
theorem _root_.solution : residueCard F = residueCard F' := by
  have h : Measure.map φ (haarIntegers F) (valBall F' 1 : Set F') = haarIntegers F' (valBall F' 1 : Set F') := by
    rw [map_haarIntegers φ h1 h2]
  rw [Measure.map_apply h1.measurable (measurableSet_valBall 1), preimage_valBall φ h1 h2,
    haarIntegers_valBall, haarIntegers_valBall] at h
  have h' : ((residueCard F : ℝ≥0) ^ (-1 : ℤ)) = ((residueCard F' : ℝ≥0) ^ (-1 : ℤ)) := by
    exact_mod_cast h
  rw [zpow_neg_one, zpow_neg_one, inv_inj] at h'
  exact_mod_cast h'
end GlobalTheory.CompanionTheory.GamEquiv
