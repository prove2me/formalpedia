-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__4b0d9f4ac105
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:40:01.443136+00:00
-- url     : https://prove2.me/submissions/59fdf670-0c7e-413a-8491-94df549df23a

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Theorems.hex_c7.hex_f2.Thm_P2M_GroundTheory_Arith_SchemeCoh_finite_H_X__e868f55d8f16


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w' u
noncomputable section
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
variable {A}
variable [IsNoetherianRing A]
namespace GroundTheory.Arith.SchemeCoh
namespace FiniteH
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : FiniteH.{w'} A S.X₁) (h₂ : FiniteH.{w'} A S.X₂) : FiniteH.{w'} A S.X₃ := fun p =>
  have := h₂ p
  have := h₁ (p + 1)
  finite_H_X₃ A hS p
end FiniteH
end GroundTheory.Arith.SchemeCoh
