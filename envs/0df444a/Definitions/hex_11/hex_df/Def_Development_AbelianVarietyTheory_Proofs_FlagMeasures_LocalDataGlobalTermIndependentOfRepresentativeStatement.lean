-- Prove2me | Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentativeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentativeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:48:24.937276+00:00
-- url     : https://prove2.me/theorems/11df3c48-c7e0-5d50-aaea-3c54788e56e2
-- title:
--   Local Data Global Term Independent Of Representative Statement
-- statement:
--   Definitions and structural lemmas for Local Data Global Term Independent Of Representative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalDataGlobalTermIndependentOfRepresentativeStatement.lean

import Mathlib
import Definitions.hex_ca.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentative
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


