-- Prove2me | Definitions.hex_51.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:56:04.041813+00:00
-- url     : https://prove2.me/theorems/51fa9377-3a2c-554d-baf1-1bae79262796
-- title:
--   Seesaw Local Part Triple Identity
-- statement:
--   Definitions and structural lemmas for Seesaw Local Part Triple Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawLocalPartTripleIdentity.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibleStatement
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluationStatement
import Definitions.hex_49.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatible
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.LemF.LeviPoint
end GlobalTheory.ThK.LemF.LeviPoint
end


