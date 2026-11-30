-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.cechHZeroEquivH_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:30:12.414215+00:00
-- url     : https://prove2.me/submissions/3775e799-aa5f-4380-b79e-4d24ca07e7a8

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_39.hex_12.Thm_GroundTheory_Arith_SchemeCoh_globalCocycleEquiv_symm_naturality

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
variable {P P' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {G G' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (φ : G ⟶ G') (hU : iSup U = ⊤) (x : cechH G.obj U 0) :
    cechHZeroEquivH G' U hU (cechHMap U φ.hom 0 x) =
      Sheaf.H.map.{w'} φ 0 (cechHZeroEquivH G U hU x) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_cls x
  simp only [cechHZeroEquivH, cechHZeroEquiv, AddEquiv.trans_apply]
  rw [Sheaf.H.equiv₀_symm_naturality]
  congr 1
  exact globalCocycleEquiv_symm_naturality U G.property G'.property hU φ.hom _
end GroundTheory.Arith.SchemeCoh
