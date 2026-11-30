-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T05:55:51.252131+00:00
-- url     : https://prove2.me/submissions/126a96fc-f037-4237-bc7c-97dc68aeb2bc

import Mathlib
import Definitions.hex_b7.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry TopCat TopologicalSpace CategoryTheory Opposite
universe u
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjTwist
variable {𝒜} {k : ℤ} {U V : (Proj 𝒜).Opens}
namespace GroundTheory.Arith.SchemeCoh.ProjTwist
theorem _root_.solution (s t : Γ(twistingSheaf 𝒜 k, U)) : val (s - t) = val s - val t := rfl
end GroundTheory.Arith.SchemeCoh.ProjTwist
