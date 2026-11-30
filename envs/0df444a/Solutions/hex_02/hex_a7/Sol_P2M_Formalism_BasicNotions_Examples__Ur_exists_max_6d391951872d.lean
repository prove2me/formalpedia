-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_exists_max_6d391951872d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:46:34.026872+00:00
-- url     : https://prove2.me/submissions/4519ffe6-ae4f-49d0-bc5e-4a73e61dc3b4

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
theorem _root_.solution (L : Subfield C) (π : C) (hL : Disc L π) :
    ∃ M, L ≤ M ∧ Maximal (fun M => Disc M π) M := by
  refine zorn_le_nonempty₀ {M | Disc M π} (fun c hc hch y hy => ⟨sSup c, fun x hx hx0 => ?_,
    fun z hz => le_sSup hz⟩) L hL
  obtain ⟨S, hS, hxS⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).mp hx
  exact hc hS x hxS hx0
end Formalism.BasicNotions.Examples₂.Ur
