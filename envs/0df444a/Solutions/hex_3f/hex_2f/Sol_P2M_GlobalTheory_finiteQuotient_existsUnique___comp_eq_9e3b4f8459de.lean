-- Prove2me | solution 1 for P2M_GlobalTheory_finiteQuotient_existsUnique___comp_eq_9e3b4f8459de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:33.959084+00:00
-- url     : https://prove2.me/submissions/a21863a2-b39c-4e4e-8751-a6ec47f613f0

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Theorems.hex_dd.hex_93.Thm_GlobalTheory_IsAffineQuotient_existsUnique_comp_eq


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
open GlobalTheory.finiteQuotient
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens ρ]
namespace GlobalTheory.finiteQuotient
theorem _root_.solution (f : X ⟶ Z) (hf : ∀ g, (ρ g).hom ≫ f = f) :
    ∃! f' : finiteQuotient ρ ⟶ Z, π ρ ≫ f' = f := by exact (isAffineQuotient ρ).existsUnique_comp_eq f hf
end GlobalTheory.finiteQuotient
