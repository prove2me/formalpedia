-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.preimage_valBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:35:19.682882+00:00
-- url     : https://prove2.me/submissions/4895003d-e1ae-49ad-b8e5-c64f28d89aff

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_4a.hex_39.Thm_GlobalTheory_CompanionTheory_GamEquiv_map_mem_valBall_iff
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
theorem _root_.solution (n : ℤ) : φ ⁻¹' (valBall F' n : Set F') = valBall F n := by
  ext x
  exact map_mem_valBall_iff φ h1 h2 n
end GlobalTheory.CompanionTheory.GamEquiv
