-- Prove2me | Definitions.hex_30.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormalCountLineIntegralitySeparationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormalCountLineIntegralitySeparationStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:00:13.604949+00:00
-- url     : https://prove2.me/theorems/3035fd34-9ae5-581c-b2ed-f28bd2ff6710
-- title:
--   Normal Count Line Integrality Separation Statement
-- statement:
--   Definitions and structural lemmas for Normal Count Line Integrality Separation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormalCountLineIntegralitySeparationStatement.lean

import Mathlib
import Definitions.hex_63.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormalCountLineIntegralitySeparation
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_07.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNml
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna Formalism.L2.SG.Pf.MainEqLoc Formalism.L2.SG.Pf.MainEqFam GlobalTheory.SnFam GlobalTheory.Core.One
attribute [local instance] Formalism.BasicNotions.Host.cmStar


