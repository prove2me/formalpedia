-- Prove2me | Definitions.hex_56.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowWeightsLocalOrbitsSumEqGenusMassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowWeightsLocalOrbitsSumEqGenusMassStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:02.54883+00:00
-- url     : https://prove2.me/theorems/56f843c0-b7bb-563c-a9c7-18bf373eb8c3
-- title:
--   Row Weights Local Orbits Sum Eq Genus Mass Statement
-- statement:
--   Definitions and structural lemmas for Row Weights Local Orbits Sum Eq Genus Mass Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowWeightsLocalOrbitsSumEqGenusMassStatement.lean

import Mathlib
import Definitions.hex_63.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowWeightsLocalOrbitsSumEqGenusMass
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs Formalism.FourierDecayAlt GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar


