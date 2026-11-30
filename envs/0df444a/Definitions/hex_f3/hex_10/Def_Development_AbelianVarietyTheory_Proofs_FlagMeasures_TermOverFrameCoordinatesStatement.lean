-- Prove2me | Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T06:28:15.807662+00:00
-- url     : https://prove2.me/theorems/f3102849-327a-4581-a9ec-faa0fead945d
-- title:
--   Term Over Frame Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Term Over Frame Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermOverFrameCoordinatesStatement.lean

import Mathlib
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical


