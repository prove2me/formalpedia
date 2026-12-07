-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PhiInfIso.phiIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:15.049761+00:00
-- url     : https://prove2.me/submissions/74708ee2-0335-42f7-8892-e64397d53763

import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Theorems.hex_49.hex_0e.Thm_GlobalTheory_CompanionTheory_PhiInfIso_phiInf_mem
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_CompanionTheory_PhiInfIso_phiInf_circle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PhiInfIso
namespace GlobalTheory.CompanionTheory.PhiInfIso
theorem _root_.solution : PHIISO := fun n => ⟨phiInf_mem n, fun z u hu => phiInf_circle n z u hu⟩
end GlobalTheory.CompanionTheory.PhiInfIso
