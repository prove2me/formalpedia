-- Prove2me | Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:44:49.429576+00:00
-- url     : https://prove2.me/theorems/115eaa9d-4e5f-56b7-b82c-fda54323141f
-- title:
--   Fixed Frames Perpendicular Vectors Statement
-- statement:
--   Definitions and structural lemmas for Fixed Frames Perpendicular Vectors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectorsStatement.lean

import Mathlib
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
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


