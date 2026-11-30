-- Prove2me | Definitions.hex_e6.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleZpowMono
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleZpowMono
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:22:55.895116+00:00
-- url     : https://prove2.me/theorems/e6eca1aa-e341-5796-a711-a538dcd7cf6f
-- title:
--   Scale Zpow Mono
-- statement:
--   Definitions and structural lemmas for Scale Zpow Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ScaleZpowMono.lean

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_e7.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GoodRankOfPrim
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
section Scale
variable {O Kf X : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X] [Module O X]
  [IsScalarTower O Kf X]
end Scale
section Be
variable {Kf : Type} [Field Kf] {n' m : ℕ}
end Be
end Formalism.MainNotions.Pf14


