-- Prove2me | solution 1 for P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:19:03.196921+00:00
-- url     : https://prove2.me/submissions/15fc9514-a7c7-48fa-ada7-f9b68709aa8c

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj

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
variable {S : Scheme.{u}} {X : Over S}
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens (overAction ρ)]
namespace GlobalTheory
namespace finiteQuotientOver
theorem _root_.solution (g : G) :
    (ρ g).hom ≫ finiteQuotientOver.π ρ = finiteQuotientOver.π ρ := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, finiteQuotientOver.π_left, ← overAction_hom]
  exact finiteQuotient.comp_π _ g
end finiteQuotientOver
end GlobalTheory
