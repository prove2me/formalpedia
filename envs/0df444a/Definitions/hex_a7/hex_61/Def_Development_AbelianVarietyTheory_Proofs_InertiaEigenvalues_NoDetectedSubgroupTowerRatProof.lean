-- Prove2me | Definitions.hex_a7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDetectedSubgroupTowerRatProof
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoDetectedSubgroupTowerRatProof
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:07:59.449124+00:00
-- url     : https://prove2.me/theorems/a76145dd-c7e3-5c06-8a63-f79fd0e6412b
-- title:
--   No Detected Subgroup Tower Rat Proof
-- statement:
--   Definitions and structural lemmas for No Detected Subgroup Tower Rat Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoDetectedSubgroupTowerRatProof.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCongruenceFiltrationFiniteTowerBoundStatement
import Definitions.hex_01.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaFiniteGaloisPadicStatement
import Definitions.hex_4f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharactersDetectRestrictNormalInfFiniteLevelStatement
import Definitions.hex_36.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisKerLeRange
import Definitions.hex_9c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeIndexMulCardMapInf
import Definitions.hex_ee.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictNormalHomMemLowerRamificationGroupZero
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrdIsEqCardInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
namespace GlobalTheory.PMon.Ram
end GlobalTheory.PMon.Ram
end


