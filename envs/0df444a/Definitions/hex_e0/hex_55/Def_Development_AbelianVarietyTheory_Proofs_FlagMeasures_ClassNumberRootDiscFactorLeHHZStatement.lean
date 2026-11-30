-- Prove2me | Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:10.347365+00:00
-- url     : https://prove2.me/theorems/e055f481-ebe4-5b75-9434-8f831792ac36
-- title:
--   Class Number Root Disc Factor Le HHZStatement
-- statement:
--   Definitions and structural lemmas for Class Number Root Disc Factor Le HHZStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberRootDiscFactorLeHHZStatement.lean

import Mathlib
import Definitions.hex_90.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZ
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


