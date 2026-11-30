-- Prove2me | Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:15.684381+00:00
-- url     : https://prove2.me/theorems/c415052b-dcf3-54a8-9095-28089eb3c477
-- title:
--   Perpendicular Rank Ideal Bound Statement
-- statement:
--   Definitions and structural lemmas for Perpendicular Rank Ideal Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBoundStatement.lean

import Mathlib
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBound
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


