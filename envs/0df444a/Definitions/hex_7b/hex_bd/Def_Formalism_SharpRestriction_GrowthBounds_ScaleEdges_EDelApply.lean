-- Prove2me | Definitions.hex_7b.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EDelApply
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EDelApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:27:58.561232+00:00
-- url     : https://prove2.me/theorems/7bbd2a82-36dc-521f-bc43-59dcac969042
-- title:
--   EDel Apply
-- statement:
--   Definitions and structural lemmas for EDel Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EDelApply.lean

import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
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
section Bound
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] {r : ℕ} (F : Frames n' r)
variable {p n' F} {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ}
end Bound
end Formalism.MainNotions.Pf14


