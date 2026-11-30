-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_ball_closed_e192ab931b7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:47:00.387124+00:00
-- url     : https://prove2.me/submissions/0959bbf9-6ad8-4189-a90c-44a80a0928f3

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (hc : IsClosed (M : Set C)) : IsClosed (ball M : Set C) :=
  hc.inter (isClosed_le continuous_norm continuous_const)
end Formalism.BasicNotions.Examples₂.Ur
