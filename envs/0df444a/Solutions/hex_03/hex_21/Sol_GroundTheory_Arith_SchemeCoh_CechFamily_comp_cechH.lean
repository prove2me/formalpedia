-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.CechFamily.comp_cechH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:43:43.351087+00:00
-- url     : https://prove2.me/submissions/326ea6c9-05ea-495b-be5c-13f0430b24cf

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
theorem _root_.solution (Φ : CechFamily U P P') (Ψ : CechFamily U P' P'') (n : ℕ)
    (x : GroundTheory.Arith.SchemeCoh.cechH P U n) :
    (Φ.comp Ψ).cechH n x = Ψ.cechH n (Φ.cechH n x) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  rfl
end GroundTheory.Arith.SchemeCoh.CechFamily
