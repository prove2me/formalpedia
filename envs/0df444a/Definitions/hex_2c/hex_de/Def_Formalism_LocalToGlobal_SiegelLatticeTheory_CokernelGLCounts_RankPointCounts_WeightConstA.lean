-- Prove2me | Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:08:56.167516+00:00
-- url     : https://prove2.me/theorems/2cde92f8-a8e2-5c43-aed5-fa53f659c7b6
-- title:
--   Weight Const A
-- statement:
--   Definitions and structural lemmas for Weight Const A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstA.lean

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section LinAlg
variable {r : ℕ}
end LinAlg
section Scale
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Scale
section Pt
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Pt
section Prod
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Prod
end Formalism.L2.SG.WConst


