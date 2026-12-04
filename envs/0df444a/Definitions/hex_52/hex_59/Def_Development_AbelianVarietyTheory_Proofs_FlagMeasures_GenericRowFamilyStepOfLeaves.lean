-- Prove2me | Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericRowFamilyStepOfLeaves
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericRowFamilyStepOfLeaves
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:21.809303+00:00
-- url     : https://prove2.me/theorems/5259ba60-9d06-5e45-a65b-775428da2797
-- title:
--   Generic Row Family Step Of Leaves
-- statement:
--   Definitions and structural lemmas for Generic Row Family Step Of Leaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericRowFamilyStepOfLeaves.lean

import Mathlib
import Definitions.hex_ea.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqFam
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
  Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqFam Formalism.MainNotions.S.LocNG GlobalTheory.SnFam
namespace GlobalTheory.SnFam.Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.SnFam.Gen


