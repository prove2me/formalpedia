-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.globalCocycleEquiv_symm_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:46.843179+00:00
-- url     : https://prove2.me/submissions/34b0b26d-0936-4505-ba29-fdb364af547f

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_11.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_push_globalCocycle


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
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P)
    (hP' : Presheaf.IsSheaf (Opens.grothendieckTopology X) P') (hU : iSup U = ⊤) (φ : P ⟶ P')
    (σ : cocycles P U 0) :
    (globalCocycleEquiv P' U hP' hU).symm (cocyclesMap U φ 0 σ) =
      φ.app _ ((globalCocycleEquiv P U hP hU).symm σ) := by
  apply (globalCocycleEquiv P' U hP' hU).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  change push U φ 0 σ.1 = (globalCocycle P' U _).1
  rw [← push_globalCocycle]
  congr 2
  exact ((globalCocycleEquiv P U hP hU).apply_symm_apply σ).symm
end GroundTheory.Arith.SchemeCoh
