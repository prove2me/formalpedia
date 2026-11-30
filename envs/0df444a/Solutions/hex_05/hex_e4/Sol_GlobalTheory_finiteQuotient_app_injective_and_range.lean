-- Prove2me | solution 1 for GlobalTheory.finiteQuotient.app_injective_and_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:33:20.971262+00:00
-- url     : https://prove2.me/submissions/1f812814-6463-4033-bff7-60b88bad7873

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Theorems.hex_5c.hex_8c.Thm_GlobalTheory_IsAffineQuotient_range_app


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
theorem _root_.solution (W : (finiteQuotient ρ).Opens) :
    Function.Injective ((π ρ).app W) ∧
      Set.range ((π ρ).app W) = {s | IsInvariantSection ρ (π ρ ⁻¹ᵁ W) s} := by exact ⟨(isAffineQuotient ρ).app_injective W, (isAffineQuotient ρ).range_app W⟩
end GlobalTheory.finiteQuotient
