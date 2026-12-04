-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:37.713138+00:00
-- url     : https://prove2.me/submissions/20e18f20-5bdd-4257-83fc-c1e48984d779

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {k n : ℕ} (a : A) (ha : a ∈ I ^ k) :
    idealPowMul I F a ha ≫ idealPowι I F (n + k) =
      idealPowι I F n ≫ smulHom F (algebraMap A Γ(X, ⊤) a) :=
  imageMapOf_ι _ _ _ _ _
end GroundTheory.Arith.SchemeCoh
