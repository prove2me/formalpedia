-- Prove2me | solution 1 for GlobalTheory.T.modulus_half_uniformizer_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:56.748281+00:00
-- url     : https://prove2.me/submissions/2675b8a7-2647-4408-96d9-e86b91f6e21f

import Mathlib
import Definitions.hex_e3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfUniformizerPower
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_6b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfUniformizerPowerStatement
import Theorems.hex_e9.hex_fe.Thm_GlobalTheory_CompanionTheory_WS_mp_uniformizer_zpow_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (m : ℤ), mp (Iwasawa.uniformizerUnit F ^ m) (1 / 2) = Spherical.sqrtQ F ^ (-m) := by
  first | exact @GlobalTheory.CompanionTheory.WS.mp_uniformizer_zpow_half | exact GlobalTheory.CompanionTheory.WS.mp_uniformizer_zpow_half | (intros; apply GlobalTheory.CompanionTheory.WS.mp_uniformizer_zpow_half <;> assumption)
end _root_.GlobalTheory.T
