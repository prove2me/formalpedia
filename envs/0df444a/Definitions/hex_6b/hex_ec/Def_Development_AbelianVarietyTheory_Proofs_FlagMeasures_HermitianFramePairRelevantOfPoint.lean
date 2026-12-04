-- Prove2me | Definitions.hex_6b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairRelevantOfPoint
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairRelevantOfPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:15:12.456658+00:00
-- url     : https://prove2.me/theorems/6bec289a-e05f-5f03-a495-acf95f85fdff
-- title:
--   Hermitian Frame Pair Relevant Of Point
-- statement:
--   Definitions and structural lemmas for Hermitian Frame Pair Relevant Of Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianFramePairRelevantOfPoint.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCharactersAgreeCommonStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver GlobalTheory.HL
open scoped Classical
namespace GlobalTheory.RelGPoint
open GlobalTheory.HL.CoordExist
end GlobalTheory.RelGPoint


