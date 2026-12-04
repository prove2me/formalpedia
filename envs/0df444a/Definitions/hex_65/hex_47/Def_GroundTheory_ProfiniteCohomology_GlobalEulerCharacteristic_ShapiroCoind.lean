-- Prove2me | Definitions.hex_65.hex_47.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind
-- name    : GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:40:19.111013+00:00
-- url     : https://prove2.me/theorems/65471063-4892-5784-b7c7-b44b3462e424
-- title:
--   Shapiro Coind
-- statement:
--   Definitions and structural lemmas for Shapiro Coind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShapiroCoind.lean

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_0a.hex_c6.Thm_GroundTheory_ProfCoh_funDiagRepresentation_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_1b.hex_72.Thm_GroundTheory_ProfCoh_sUnitsInvariantsEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.funDiagRepresentation_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
section FunIso
variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) (A : Rep.{u} k G)
theorem coindResSubtype_apply_mul (f : Rep.coind U.subtype (Rep.res U.subtype A)) (u : U) (y : G) :
    f.1 ((u : G) * y) = A.ρ (u : G) (f.1 y) :=
  f.2 u y
def coindResToFun (f : Rep.coind U.subtype (Rep.res U.subtype A)) : G ⧸ U → A :=
  fun c => Quotient.liftOn' c (fun y => A.ρ y (f.1 y⁻¹)) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    have h1 : b⁻¹ = ((⟨a⁻¹ * b, hab⟩⁻¹ : U) : G) * a⁻¹ := by simp
    rw [h1, coindResSubtype_apply_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    simp
@[simp]
theorem coindResToFun_mk (f : Rep.coind U.subtype (Rep.res U.subtype A)) (y : G) :
    coindResToFun U A f (QuotientGroup.mk y) = A.ρ y (f.1 y⁻¹) :=
  rfl
theorem funToCoindRes_mem (F : G ⧸ U → A) :
    (fun y : G => A.ρ y (F (QuotientGroup.mk y⁻¹))) ∈
      Representation.coindV U.subtype (Rep.res U.subtype A).ρ := by
  intro u y
  have hq : (QuotientGroup.mk ((U.subtype u * y)⁻¹) : G ⧸ U) = QuotientGroup.mk y⁻¹ := by
    rw [QuotientGroup.eq]
    simp
  change A.ρ (U.subtype u * y) (F (QuotientGroup.mk ((U.subtype u * y)⁻¹))) =
    A.ρ (u : G) (A.ρ y (F (QuotientGroup.mk y⁻¹)))
  rw [hq, map_mul, Module.End.mul_apply]
  rfl
def coindResEquivFunDiag :
    (Rep.coind U.subtype (Rep.res U.subtype A)).ρ.Equiv (funDiagRepresentation (G ⧸ U) A.ρ) where
  toFun := coindResToFun U A
  map_add' f f' := funext fun c => by
    induction c using QuotientGroup.induction_on with
    | H y => simp [coindResToFun_mk]
  map_smul' r f := funext fun c => by
    induction c using QuotientGroup.induction_on with
    | H y => simp [coindResToFun_mk]
  invFun F := ⟨fun y => A.ρ y (F (QuotientGroup.mk y⁻¹)), funToCoindRes_mem U A F⟩
  left_inv f := by
    apply Subtype.ext
    funext y
    change A.ρ y (A.ρ y⁻¹ (f.1 y⁻¹⁻¹)) = f.1 y
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, inv_inv, Module.End.one_apply]
  right_inv F := funext fun c => by
    induction c using QuotientGroup.induction_on with
    | H y =>
      change A.ρ y (A.ρ y⁻¹ (F (QuotientGroup.mk y⁻¹⁻¹))) = F (QuotientGroup.mk y)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, inv_inv, Module.End.one_apply]
  isIntertwining' g := by
    refine LinearMap.ext fun f => funext fun c => ?_
    induction c using QuotientGroup.induction_on with
    | H y =>
      change A.ρ y (f.1 (y⁻¹ * g)) = A.ρ g (A.ρ (g⁻¹ * y) (f.1 (g⁻¹ * y)⁻¹))
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv]
def coindResIsoFunDiagRep : Rep.coind U.subtype (Rep.res U.subtype A) ≅ funDiagRep (G ⧸ U) A :=
  Rep.mkIso (coindResEquivFunDiag U A)
end FunIso
section Inflation
variable {k G Γ : Type u} [CommRing k] [Group G] [Group Γ] (π : G →* Γ) (D : Subgroup Γ)
def quotientComapMap : G ⧸ D.comap π → Γ ⧸ D :=
  Quotient.map' π fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [Subgroup.mem_comap] using h
@[simp]
theorem quotientComapMap_mk (g : G) :
    quotientComapMap π D (QuotientGroup.mk g) = QuotientGroup.mk (π g) :=
  rfl
theorem quotientComapMap_smul (g : G) (x : G ⧸ D.comap π) :
    quotientComapMap π D (g • x) = π g • quotientComapMap π D x := by
  induction x using QuotientGroup.induction_on with
  | H y =>
    rw [MulAction.Quotient.smul_mk, quotientComapMap_mk, quotientComapMap_mk, MulAction.Quotient.smul_mk,
      smul_eq_mul, smul_eq_mul, map_mul]
variable {π} (hπ : Function.Surjective π)
include hπ in
theorem quotientComapMap_bijective : Function.Bijective (quotientComapMap π D) := by
  constructor
  · intro x y h
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        rw [quotientComapMap_mk, quotientComapMap_mk, QuotientGroup.eq] at h
        rw [QuotientGroup.eq, Subgroup.mem_comap]
        simpa using h
  · intro c
    induction c using QuotientGroup.induction_on with
    | H γ =>
      obtain ⟨g, rfl⟩ := hπ γ
      exact ⟨QuotientGroup.mk g, rfl⟩
noncomputable def quotientComapEquiv : G ⧸ D.comap π ≃ Γ ⧸ D :=
  Equiv.ofBijective _ (quotientComapMap_bijective D hπ)
variable (X : Rep.{u} k Γ)
noncomputable def resFunDiagEquiv :
    (Rep.res π (funDiagRep (Γ ⧸ D) X)).ρ.Equiv (funDiagRep (G ⧸ D.comap π) (Rep.res π X)).ρ where
  toLinearEquiv := LinearEquiv.funCongrLeft k X (quotientComapEquiv D hπ)
  isIntertwining' g := by
    refine LinearMap.ext fun F => funext fun y => ?_
    change X.ρ (π g) (F ((π g)⁻¹ • quotientComapMap π D y)) =
      X.ρ (π g) (F (quotientComapMap π D (g⁻¹ • y)))
    rw [quotientComapMap_smul, map_inv]
noncomputable def resFunDiagRepIso :
    Rep.res π (funDiagRep (Γ ⧸ D) X) ≅ funDiagRep (G ⧸ D.comap π) (Rep.res π X) :=
  Rep.mkIso (resFunDiagEquiv D hπ X)
noncomputable def resFunDiagRepIsoCoindRes :
    Rep.res π (funDiagRep (Γ ⧸ D) X) ≅
      Rep.coind (D.comap π).subtype (Rep.res (D.comap π).subtype (Rep.res π X)) :=
  resFunDiagRepIso D hπ X ≪≫ (coindResIsoFunDiagRep (D.comap π) (Rep.res π X)).symm
end Inflation
section Card
variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) (B : Rep.{u} k U)
theorem mul_out_mk_inv_mem (y : G) : y * (QuotientGroup.mk y⁻¹ : G ⧸ U).out ∈ U := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U y⁻¹
  rw [hh, mul_inv_cancel_left]
  exact h.2
def coindCosetElt (y : G) : U :=
  ⟨y * (QuotientGroup.mk y⁻¹ : G ⧸ U).out, mul_out_mk_inv_mem U y⟩
theorem coindCosetElt_mul (u : U) (y : G) :
    coindCosetElt U ((u : G) * y) = u * coindCosetElt U y := by
  have hq : (QuotientGroup.mk ((u : G) * y)⁻¹ : G ⧸ U) = QuotientGroup.mk y⁻¹ := by
    rw [QuotientGroup.eq]
    simp
  apply Subtype.ext
  change (u : G) * y * (QuotientGroup.mk ((u : G) * y)⁻¹ : G ⧸ U).out =
    (u : G) * (y * (QuotientGroup.mk y⁻¹ : G ⧸ U).out)
  rw [hq, mul_assoc]
def coindOfCosetFun (φ : G ⧸ U → B) : Rep.coind U.subtype B :=
  ⟨fun y => B.ρ (coindCosetElt U y) (φ (QuotientGroup.mk y⁻¹)), fun u y => by
    have hq : (QuotientGroup.mk ((U.subtype u * y)⁻¹) : G ⧸ U) = QuotientGroup.mk y⁻¹ := by
      rw [QuotientGroup.eq]
      simp
    change B.ρ (coindCosetElt U ((u : G) * y)) (φ (QuotientGroup.mk ((U.subtype u * y)⁻¹))) =
      B.ρ u (B.ρ (coindCosetElt U y) (φ (QuotientGroup.mk y⁻¹)))
    rw [hq, coindCosetElt_mul, map_mul, Module.End.mul_apply]⟩
def coindToCosetFun (f : Rep.coind U.subtype B) : G ⧸ U → B :=
  fun c => f.1 c.out⁻¹
end Card
section Transport
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
end Transport
end
end GroundTheory.ProfCoh


