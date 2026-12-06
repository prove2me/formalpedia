-- Prove2me | Definitions.hex_f8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGlobalCongruenceLatticeTypedPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGlobalCongruenceLatticeTypedPlaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:02.899507+00:00
-- url     : https://prove2.me/theorems/f8e503a3-a48f-59d7-8652-9624528c0476
-- title:
--   Local Global Congruence Lattice Typed Place Statement
-- statement:
--   Definitions and structural lemmas for Local Global Congruence Lattice Typed Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalGlobalCongruenceLatticeTypedPlaceStatement.lean

import Mathlib
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGlobalCongruenceLatticeTypedPlace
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


