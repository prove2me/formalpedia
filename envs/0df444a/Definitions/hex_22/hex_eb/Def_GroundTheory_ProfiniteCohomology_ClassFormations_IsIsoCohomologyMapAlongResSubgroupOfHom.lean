-- Prove2me | Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
-- name    : GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:30:09.237698+00:00
-- url     : https://prove2.me/theorems/22eb3de9-fa09-4a1a-8d42-5f006f09147d
-- title:
--   Is Iso Cohomology Map Along Res Subgroup Of Hom
-- statement:
--   Definitions and structural lemmas for Is Iso Cohomology Map Along Res Subgroup Of Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
section Congr
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
omit [IsTopologicalGroup H] in

theorem cohomologyMapAlong_eq_id {φ : G →* G} (hφ : Continuous φ) (f : Rep.res φ A ⟶ A)
    (h : φ = MonoidHom.id G) (hf : ∀ a : A, f.hom a = a) (n : ℕ) :
    cohomologyMapAlong φ hφ f n = 𝟙 _ := by
  subst h
  have : f = 𝟙 A := by
    ext a
    exact hf a
  subst this
  exact cohomologyMapAlong_id n
end Congr
section Iso
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
noncomputable def resInvHom (e : H ≃* G) (f : Rep.res e.toMonoidHom A ⟶ B)
    (hf : Function.Bijective f.hom) : Rep.res e.symm.toMonoidHom B ⟶ A :=
  Rep.ofHom
    { toLinearMap := (LinearEquiv.ofBijective f.hom.toLinearMap hf).symm.toLinearMap
      isIntertwining' := fun g => by
        ext b
        set L := LinearEquiv.ofBijective f.hom.toLinearMap hf
        apply L.injective
        have h2 : f.hom (A.ρ (e (e.symm g)) (L.symm b)) = B.ρ (e.symm g) (f.hom (L.symm b)) :=
          LinearMap.congr_fun (f.hom.isIntertwining' (e.symm g)) (L.symm b)
        rw [MulEquiv.apply_symm_apply] at h2
        have h3 : f.hom (L.symm b) = b := L.apply_symm_apply b
        rw [h3] at h2
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
        exact h2.symm }
omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [IsDiscreteRep A] [IsDiscreteRep B] in
theorem resInvHom_hom_apply (e : H ≃* G) (f : Rep.res e.toMonoidHom A ⟶ B)
    (hf : Function.Bijective f.hom) (b : B) :
    f.hom ((resInvHom e f hf).hom b) = b :=
  (LinearEquiv.ofBijective f.hom.toLinearMap hf).apply_symm_apply b
omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [IsDiscreteRep A] [IsDiscreteRep B] in
theorem resInvHom_hom_apply' (e : H ≃* G) (f : Rep.res e.toMonoidHom A ⟶ B)
    (hf : Function.Bijective f.hom) (a : A) :
    (resInvHom e f hf).hom (f.hom a) = a :=
  (LinearEquiv.ofBijective f.hom.toLinearMap hf).symm_apply_apply a
theorem isIso_cohomologyMapAlong_of_mulEquiv (e : H ≃* G) (he : Continuous e.toMonoidHom)
    (he' : Continuous e.symm.toMonoidHom) (f : Rep.res e.toMonoidHom A ⟶ B) (hf : Function.Bijective f.hom)
    (n : ℕ) : IsIso (cohomologyMapAlong e.toMonoidHom he f n) := by
  refine ⟨cohomologyMapAlong e.symm.toMonoidHom he' (resInvHom e f hf) n, ?_, ?_⟩
  · rw [← cohomologyMapAlong_comp]
    exact cohomologyMapAlong_eq_id _ _ (by ext; simp) (fun a => resInvHom_hom_apply' e f hf a) n
  · rw [← cohomologyMapAlong_comp]
    exact cohomologyMapAlong_eq_id _ _ (by ext; simp) (fun b => resInvHom_hom_apply e f hf b) n
end Iso
section ResLE
variable (A : Rep.{u} k G) [IsDiscreteRep A]
end ResLE
section SubgroupOf
variable {U V : Subgroup G} (h : V ≤ U)
omit [IsTopologicalGroup G] in

theorem continuous_subgroupOfEquivOfLe : Continuous (Subgroup.subgroupOfEquivOfLe h).toMonoidHom :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
omit [IsTopologicalGroup G] in

theorem continuous_subgroupOfEquivOfLe_symm :
    Continuous (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _
variable (A : Rep.{u} k G)
def resSubgroupOfHom :
    Rep.res (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (Rep.res (V.subgroupOf U).subtype (Rep.res U.subtype A)) ⟶ Rep.res V.subtype A :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
variable [IsDiscreteRep A]
omit h in

instance isDiscreteRep_res_res (W : Subgroup G) (S : Subgroup W) :
    IsDiscreteRep (Rep.res S.subtype (Rep.res W.subtype A)) :=
  isDiscreteRep_res_subtype _ _
instance isIso_cohomologyMapAlong_resSubgroupOfHom (n : ℕ) :
    IsIso (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n) :=
  isIso_cohomologyMapAlong_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h).symm
    (continuous_subgroupOfEquivOfLe_symm h) (continuous_subgroupOfEquivOfLe h) _
    (show Function.Bijective (id : A → A) from Function.bijective_id) n
end SubgroupOf
namespace QZ
end QZ
namespace PreClassFormation
variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
end PreClassFormation
namespace ClassFormation
variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
noncomputable def invEquiv (U : OpenSubgroup G) : H2Open C U ≃+ QZ :=
  AddEquiv.ofBijective (F.inv U) (F.inv_bijective U)
def toClassFormationAt (P : Set Nat.Primes) : ClassFormationAt P C where
  toPreClassFormation := F.toPreClassFormation
  inv_injective U := (F.inv_bijective U).1
  primaryComponent_le_range U _ _ x _ := (F.inv_bijective U).2 x
end ClassFormation
end GroundTheory.ProfCoh


