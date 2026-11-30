-- Prove2me | solution 1 for GlobalTheory.exists_isAffineQuotient_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:59:04.369138+00:00
-- url     : https://prove2.me/submissions/6f0b5bc5-7d58-42fe-9211-3c5c69d5c279

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Theorems.hex_8e.hex_a8.Thm_GlobalTheory_IsAffineQuotient_orbitsInAffineOpens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}
namespace GlobalTheory
theorem _root_.solution [Finite G] (ρ : G →* Aut X) :
    (∃ (Y : Scheme.{u}) (π : X ⟶ Y), IsAffineQuotient ρ π) ↔ OrbitsInAffineOpens ρ := by
  constructor
  · rintro ⟨Y, π, h⟩
    exact h.orbitsInAffineOpens
  · intro _
    exact ⟨_, _, finiteQuotient.isAffineQuotient ρ⟩
end GlobalTheory
