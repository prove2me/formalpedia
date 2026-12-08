-- Prove2me | Definitions.hex_cf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationIntertwinesTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationIntertwinesTheta
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:23:04.183006+00:00
-- url     : https://prove2.me/theorems/cf6f48af-9828-5ab1-8183-2636d8bc7da2
-- title:
--   Config BEvaluation Intertwines Theta
-- statement:
--   Definitions and structural lemmas for Config BEvaluation Intertwines Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationIntertwinesTheta.lean

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearBarModelTripleStatement
import Definitions.hex_59.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRelationContinuousStatement
import Definitions.hex_b7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibilityAltBis
import Definitions.hex_ac.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
namespace GlobalTheory.ConeSoB
end GlobalTheory.ConeSoB


