-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:40.984744+00:00
-- url     : https://prove2.me/submissions/f0ce7d4f-3df0-42bb-b5c0-db30b3cddab3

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
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (g : M[X]) (h : ∀ n, ‖(g.coeff n : C)‖ ≤ 1) : g ∈ lifts (algebraMap (ball M) M) :=
  (lifts_iff_coeff_lifts g).mpr fun n => ⟨⟨g.coeff n, (g.coeff n).2, h n⟩, rfl⟩
end Formalism.BasicNotions.Examples₂.Ur
