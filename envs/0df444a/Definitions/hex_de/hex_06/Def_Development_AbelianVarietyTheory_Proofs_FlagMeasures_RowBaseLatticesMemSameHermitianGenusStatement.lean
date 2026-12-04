-- Prove2me | Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:48:54.604861+00:00
-- url     : https://prove2.me/theorems/de0613d3-a2ce-574f-bf86-380ab5b6d5fa
-- title:
--   Row Base Lattices Mem Same Hermitian Genus Statement
-- statement:
--   Definitions and structural lemmas for Row Base Lattices Mem Same Hermitian Genus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowBaseLatticesMemSameHermitianGenusStatement.lean

import Mathlib
import Definitions.hex_db.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenus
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


