-- Prove2me | Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:44:56.807797+00:00
-- url     : https://prove2.me/theorems/fe0593c6-e126-5ed1-9a84-e641b6a7f2d4
-- title:
--   Scale Neg Mono
-- statement:
--   Definitions and structural lemmas for Scale Neg Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ScaleNegMono.lean

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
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
end Formalism.MainNotions.Pf14


