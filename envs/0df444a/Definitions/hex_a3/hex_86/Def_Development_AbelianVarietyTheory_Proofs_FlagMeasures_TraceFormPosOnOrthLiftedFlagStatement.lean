-- Prove2me | Definitions.hex_a3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlagStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlagStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:02:08.07394+00:00
-- url     : https://prove2.me/theorems/a3866a98-7867-5506-8a1f-73355db23a68
-- title:
--   Trace Form Pos On Orth Lifted Flag Statement
-- statement:
--   Definitions and structural lemmas for Trace Form Pos On Orth Lifted Flag Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormPosOnOrthLiftedFlagStatement.lean

import Mathlib
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlag
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


