-- Prove2me | Definitions.hex_a8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParOfNodeGap
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParOfNodeGap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:08:49.379226+00:00
-- url     : https://prove2.me/theorems/a8d094c7-94af-5125-b7d7-43d468365450
-- title:
--   Chain Par Of Node Gap
-- statement:
--   Definitions and structural lemmas for Chain Par Of Node Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParOfNodeGap.lean

import Mathlib
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig lamS lamT StepGap)
open GlobalTheory.Chain.ItPairCompare GlobalTheory.Chain.ParOfSizes
namespace GlobalTheory.Chain.ParOfNodeGap
end GlobalTheory.Chain.ParOfNodeGap
end


