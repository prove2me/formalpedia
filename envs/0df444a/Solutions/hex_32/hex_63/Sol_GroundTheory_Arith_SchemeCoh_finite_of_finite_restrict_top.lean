-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finite_of_finite_restrict_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:27.437601+00:00
-- url     : https://prove2.me/submissions/c6e1fd26-1ebc-40ba-875f-977242bc73a5

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_54.hex_34.Thm_GroundTheory_Arith_SchemeCoh_finite_of_semilinear
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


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
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) (U : X.Opens)
    [Module.Finite Γ(U, ⊤) Γ(F.restrict U.ι, ⊤)] :
    Module.Finite Γ(X, U.ι ''ᵁ ⊤) Γ(F, U.ι ''ᵁ ⊤) := by
  refine finite_of_semilinear (U.ι.appIso ⊤).hom.hom
    (ConcreteCategory.bijective_of_isIso (U.ι.appIso ⊤).hom).2
    (F.restrictAppIso U.ι ⊤).addCommGroupIsoToAddEquiv.symm fun r m => ?_
  have hs := congrArg (fun φ : Γ(F, U.ι ''ᵁ ⊤) ⟶ Γ(F.restrict U.ι, ⊤) => φ m)
    (Scheme.Modules.smul_restrictAppIso_inv U.ι F ⊤ r)
  exact hs
end GroundTheory.Arith.SchemeCoh
