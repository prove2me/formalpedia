-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.isUnramified_comp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:43.47604+00:00
-- url     : https://prove2.me/submissions/6ce01d7d-8738-474b-8db3-3f5151e14c98

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_11.hex_79.Thm_GlobalTheory_CompanionTheory_GamEquiv_filt_le_ker_iff
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
namespace GlobalTheory.CompanionTheory.GamEquiv
theorem _root_.solution (μ : F'ˣ →* ℂˣ) :
    IsUnramifiedChar (μ.comp (um φ)) ↔ IsUnramifiedChar μ :=
  filt_le_ker_iff φ h1 h2 μ 0
end GlobalTheory.CompanionTheory.GamEquiv
