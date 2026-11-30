-- Prove2me | Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:47:18.571398+00:00
-- url     : https://prove2.me/theorems/128a8eae-bd37-5c13-a810-f06a6615f574
-- title:
--   Linear Forms Bounded Representatives Statement
-- statement:
--   Definitions and structural lemmas for Linear Forms Bounded Representatives Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearFormsBoundedRepresentativesStatement.lean

import Mathlib
import Definitions.hex_15.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentatives
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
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


