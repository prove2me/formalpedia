-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.ValLe.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:27:12.754673+00:00
-- url     : https://prove2.me/submissions/9af6a6c0-5ab9-432e-95f4-66945781378e

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
namespace ValLe
theorem _root_.solution {O Kf : Type*} [CommRing O] [Field Kf] [Algebra O Kf] {π : O} {D D' : ℕ} {x : Kf}
    (h : ValLe π D x) (hD : D ≤ D') : ValLe π D' x := by
  obtain ⟨a, b, hx, hab⟩ := h
  refine ⟨a, b * π ^ (D' - D), hx, ?_⟩
  rw [← mul_assoc, hab, ← pow_add, Nat.add_sub_cancel' hD]
end ValLe
end Formalism.MainNotions.Pf14
