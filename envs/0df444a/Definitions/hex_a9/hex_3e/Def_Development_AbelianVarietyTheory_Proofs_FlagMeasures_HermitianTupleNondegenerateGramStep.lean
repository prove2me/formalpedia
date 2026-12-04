-- Prove2me | Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTupleNondegenerateGramStep
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTupleNondegenerateGramStep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:59:26.032636+00:00
-- url     : https://prove2.me/theorems/a93e91f9-c292-5d9c-9049-7378d0cf85e8
-- title:
--   Hermitian Tuple Nondegenerate Gram Step
-- statement:
--   Definitions and structural lemmas for Hermitian Tuple Nondegenerate Gram Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianTupleNondegenerateGramStep.lean

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_95.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormGramAtOrigin
import Definitions.hex_42.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolumeSpans
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_37.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_VanishingOrbitalPoints
import Definitions.hex_f5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalInvariants
import Definitions.hex_46.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalCount
import Definitions.hex_ef.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlInvHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
namespace GlobalTheory.RowNGClosed
end GlobalTheory.RowNGClosed


