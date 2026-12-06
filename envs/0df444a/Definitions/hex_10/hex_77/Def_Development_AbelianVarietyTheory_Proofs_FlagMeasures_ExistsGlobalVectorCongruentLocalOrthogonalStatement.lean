-- Prove2me | Definitions.hex_10.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalVectorCongruentLocalOrthogonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalVectorCongruentLocalOrthogonalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:41.990194+00:00
-- url     : https://prove2.me/theorems/10777636-e8b0-5f84-8996-2ce957870c01
-- title:
--   Exists Global Vector Congruent Local Orthogonal Statement
-- statement:
--   Definitions and structural lemmas for Exists Global Vector Congruent Local Orthogonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGlobalVectorCongruentLocalOrthogonalStatement.lean

import Mathlib
import Definitions.hex_61.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalVectorCongruentLocalOrthogonal
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


