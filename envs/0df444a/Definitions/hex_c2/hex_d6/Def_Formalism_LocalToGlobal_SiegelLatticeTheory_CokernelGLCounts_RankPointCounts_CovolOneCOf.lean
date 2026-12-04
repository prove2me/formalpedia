-- Prove2me | Definitions.hex_c2.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOneCOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOneCOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:23.554473+00:00
-- url     : https://prove2.me/theorems/c2d6c588-aab6-51f2-b86e-b006619d56a0
-- title:
--   Covol One COf
-- statement:
--   Definitions and structural lemmas for Covol One COf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CovolOneCOf.lean

import Mathlib
import Definitions.hex_47.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ChartC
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.NGCut.SplitEmbedding
namespace Formalism.L2.SG.NGCut.StabilizerCovolume
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.NGCut.StabilizerCovolume


