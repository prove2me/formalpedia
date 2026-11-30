-- Prove2me | Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:23.349976+00:00
-- url     : https://prove2.me/theorems/63585028-9700-5b11-842b-44537ba42aa7
-- title:
--   SPbound
-- statement:
--   Definitions and structural lemmas for SPbound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SPbound.lean

import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
section Pos
variable {n' : ℕ} [NeZero n']
end Pos
section Fr
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
end Fr
end Formalism.MainNotions.Pf14


