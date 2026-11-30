-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.cechH.linearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:11:01.485167+00:00
-- url     : https://prove2.me/submissions/e1bc6bdf-886c-476b-9593-1794aa7fba2c

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor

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
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable {X : Scheme.{u}} {ι : Type w} (U : ι → X.Opens) (A : Type*) [CommRing A]
  [Algebra A Γ(X, ⊤)]
namespace GroundTheory.Arith.SchemeCoh
namespace cechH
theorem _root_.solution {F G : X.Modules} (φ : F ⟶ G) (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechH.linearMap U A φ n x = cechHMap U (modulesAbMap φ).hom n x := rfl
end cechH
end GroundTheory.Arith.SchemeCoh
