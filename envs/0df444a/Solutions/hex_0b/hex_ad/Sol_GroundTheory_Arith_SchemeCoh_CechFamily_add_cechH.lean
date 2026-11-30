-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.CechFamily.add_cechH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:52.697361+00:00
-- url     : https://prove2.me/submissions/23fa31e5-0bbb-40e0-b0d8-e1a9a1ef7478

import Mathlib
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily
import Theorems.hex_04.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_CechFamily_cechH_cls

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
theorem _root_.solution (Φ Ψ : CechFamily U P P') (n : ℕ) (x : GroundTheory.Arith.SchemeCoh.cechH P U n) :
    (Φ.add Ψ).cechH n x = Φ.cechH n x + Ψ.cechH n x := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  rw [cechH_cls, cechH_cls, cechH_cls]
  exact cls_congr U (by funext i; rfl) _ (by
    rw [map_add, ← cochain_d, ← cochain_d, hσ, map_zero, map_zero, add_zero])
end GroundTheory.Arith.SchemeCoh.CechFamily
