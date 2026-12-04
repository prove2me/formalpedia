-- Prove2me | Definitions.hex_88.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:22:40.82115+00:00
-- url     : https://prove2.me/theorems/88bc2a7b-f2ca-5924-b180-61819b1ff683
-- title:
--   Corank One Scalar Pair Symmetric
-- statement:
--   Definitions and structural lemmas for Corank One Scalar Pair Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CorankOneScalarPairSymmetric.lean

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ScalSymm
open Formalism.L2.SG.NGCut
end GlobalTheory.ScalSymm


