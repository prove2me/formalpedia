-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.isCoherent_freeP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:37:56.595482+00:00
-- url     : https://prove2.me/submissions/04cc6928-bf17-4d49-9ed7-c7f4cd986f73

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_80.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_free_total
import Theorems.hex_ea.hex_a9.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_sections_unit
import Theorems.hex_f2.hex_55.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_sum_app_apply
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (I : Type u) [Finite I] : IsCoherent (freeP A n I) := by
  classical
  have := Fintype.ofFinite I
  refine ⟨inferInstanceAs (SheafOfModules.free I).IsQuasicoherent, fun U _ => ?_⟩
  have := finite_sections_unit (A := A) (n := n) U
  let ιL : I → Γ(𝟙_ (projectiveSpace A n).Modules, U)
      →ₗ[Γ(projectiveSpace A n, U)] Γ(freeP A n I, U) := fun i =>
    { toFun := (ιP i).app U
      map_add' := map_add _
      map_smul' := fun r x => Scheme.Modules.Hom.app_smul _ r x }
  let Φ : (I → Γ(𝟙_ (projectiveSpace A n).Modules, U))
      →ₗ[Γ(projectiveSpace A n, U)] Γ(freeP A n I, U) := ∑ i, (ιL i).comp (LinearMap.proj i)
  refine Module.Finite.of_surjective Φ fun x => ⟨fun i => (πP i).app U x, ?_⟩
  have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U x)
    (free_total (A := A) (n := n) (I := I))
  simp only [sum_app_apply, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
  simp only [Φ, ιL, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact h
end GroundTheory.Arith.SchemeCoh.ProjSpace
