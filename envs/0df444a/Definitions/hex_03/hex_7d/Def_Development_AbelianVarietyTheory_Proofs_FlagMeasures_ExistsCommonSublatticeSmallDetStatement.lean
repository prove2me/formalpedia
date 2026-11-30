-- Prove2me | Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:36.536624+00:00
-- url     : https://prove2.me/theorems/037d8d44-408a-52d7-b8de-fca752d6559e
-- title:
--   Exists Common Sublattice Small Det Statement
-- statement:
--   Definitions and structural lemmas for Exists Common Sublattice Small Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCommonSublatticeSmallDetStatement.lean

import Mathlib
import Definitions.hex_8b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDet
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


