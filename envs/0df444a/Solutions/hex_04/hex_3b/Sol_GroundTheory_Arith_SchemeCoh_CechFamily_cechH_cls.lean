-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.CechFamily.cechH_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:00.199063+00:00
-- url     : https://prove2.me/submissions/d41444ad-97a7-44ab-b917-468564fe8238

import Mathlib
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily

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
open CategoryTheory Opposite TopologicalSpace
universe w u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
  {P P' P'' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
open GroundTheory.Arith.SchemeCoh.CechFamily
variable {U}
noncomputable section
namespace GroundTheory.Arith.SchemeCoh.CechFamily
theorem _root_.solution (Φ : CechFamily U P P') {n : ℕ} (σ : Cochain P U n) (hσ : d P U n σ = 0) :
    Φ.cechH n (cls σ hσ) = cls (Φ.cochain n σ) (by rw [← cochain_d, hσ, map_zero]) := rfl
end GroundTheory.Arith.SchemeCoh.CechFamily
