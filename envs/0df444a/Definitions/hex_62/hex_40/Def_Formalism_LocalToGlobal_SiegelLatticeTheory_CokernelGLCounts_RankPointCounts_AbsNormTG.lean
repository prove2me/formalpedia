-- Prove2me | Definitions.hex_62.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AbsNormTG
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AbsNormTG
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:20:15.967541+00:00
-- url     : https://prove2.me/theorems/6240cac3-a6d5-5fd1-ba73-b78cc6248c6f
-- title:
--   Abs Norm TG
-- statement:
--   Definitions and structural lemmas for Abs Norm TG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AbsNormTG.lean

import Mathlib
import Definitions.hex_3e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormBound
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.NGCut.NormalIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.L2.SG.NGCut.NormalIntegrality


