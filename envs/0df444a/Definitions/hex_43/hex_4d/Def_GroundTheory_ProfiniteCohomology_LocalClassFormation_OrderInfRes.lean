-- Prove2me | Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:51:37.137581+00:00
-- url     : https://prove2.me/theorems/434db456-9500-5ee3-bbfd-5d65e1f67b6f
-- title:
--   Order Inf Res
-- statement:
--   Definitions and structural lemmas for Order Inf Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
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
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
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
open CategoryTheory CategoryTheory.Limits
universe u
section Tower
theorem additive_units_ext {M : Type u} [Field M] {x y : Additive Mˣ}
    (h : ((Additive.toMul x : Mˣ) : M) = ((Additive.toMul y : Mˣ) : M)) : x = y :=
  Additive.toMul.injective (Units.ext h)
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
def galRestrictScalars : Gal(M/F) →* Gal(M/K) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp]
theorem galRestrictScalars_apply (σ : Gal(M/F)) (x : M) : galRestrictScalars K F M σ x = σ x :=
  rfl
theorem galRestrictScalars_injective : Function.Injective (galRestrictScalars K F M) :=
  fun _ _ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x
def unitsResScalarsHom :
    Rep.res (galRestrictScalars K F M) (galUnits.{u} K M) ⟶ galUnits.{u} F M :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
noncomputable def unitsRes (n : ℕ) :
    groupCohomology (galUnits.{u} K M) n ⟶ groupCohomology (galUnits.{u} F M) n :=
  groupCohomology.map (galRestrictScalars K F M) (unitsResScalarsHom K F M) n
variable [Normal K F]
noncomputable def unitsInclHom :
    Rep.res (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) F) (galUnits.{u} K F) ⟶
      galUnits.{u} K M :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive Fˣ) (B := Additive Mˣ)
    (MonoidHom.toAdditive (Units.map ((algebraMap F M : F →+* M) : F →* M))), fun σ => by
    ext x
    exact AlgEquiv.restrictNormal_commutes σ F ((Additive.toMul (α := Fˣ) x : Fˣ) : F)⟩
noncomputable def unitsInfl (n : ℕ) :
    groupCohomology (galUnits.{u} K F) n ⟶ groupCohomology (galUnits.{u} K M) n :=
  groupCohomology.map (AlgEquiv.restrictNormalHom F) (unitsInclHom K F M) n
variable [FiniteDimensional K M] [IsGalois K M]
noncomputable abbrev galFixing : Subgroup Gal(M/K) :=
  (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) F).ker
omit [FiniteDimensional K M] [IsGalois K M] in
theorem mem_galFixing_iff (σ : Gal(M/K)) :
    σ ∈ galFixing K F M ↔ ∀ x : F, σ (algebraMap F M x) = algebraMap F M x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ F x]
    change algebraMap F M ((AlgEquiv.restrictNormalHom F σ) x) = _
    rw [h]
    rfl
  · intro h
    ext x
    apply (algebraMap F M).injective
    change algebraMap F M ((AlgEquiv.restrictNormal σ F) x) = _
    rw [AlgEquiv.restrictNormal_commutes, h]
    rfl
omit [FiniteDimensional K M] [IsGalois K M] in
theorem range_galRestrictScalars : (galRestrictScalars K F M).range = galFixing K F M := by
  ext σ
  rw [mem_galFixing_iff]
  constructor
  · rintro ⟨τ, rfl⟩ x
    exact τ.commutes x
  · intro h
    exact ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) h, AlgEquiv.ext fun _ => rfl⟩
noncomputable def galFixingEquiv : Gal(M/F) ≃* galFixing K F M :=
  (MonoidHom.ofInjective (galRestrictScalars_injective K F M)).trans
    (MulEquiv.subgroupCongr (range_galRestrictScalars K F M))
omit [FiniteDimensional K M] [IsGalois K M] in
@[simp]
theorem coe_galFixingEquiv_apply (σ : Gal(M/F)) (x : M) :
    (galFixingEquiv K F M σ : Gal(M/K)) x = σ x :=
  rfl
noncomputable def galFixingCohomologyIso (n : ℕ) :
    groupCohomology (galUnits.{u} F M) n ≅
      groupCohomology (Rep.res (galFixing K F M).subtype (galUnits.{u} K M)) n :=
  groupCohomology.mapIso (galFixingEquiv K F M) (LinearEquiv.refl _ _)
    (fun _ => LinearMap.ext fun _ => rfl) n
noncomputable def unitsToInvariantsTower :
    Additive Fˣ →ₗ[ULift.{u} ℤ]
      Representation.invariants ((galUnits.{u} K M).ρ.comp (galFixing K F M).subtype) :=
  LinearMap.codRestrict _ (unitsInclHom K F M).hom.toLinearMap fun x σ => by
    apply Additive.toMul.injective
    apply Units.ext
    exact (mem_galFixing_iff K F M σ.1).1 σ.2 _
theorem unitsToInvariantsTower_bijective : Function.Bijective (unitsToInvariantsTower K F M) := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite K F M
  have : IsGalois F M := IsGalois.tower_top_of_isGalois K F M
  constructor
  · intro x y h
    have h' := congrArg (fun v => ((Additive.toMul (α := Mˣ) v.1 : Mˣ) : M)) h
    apply Additive.toMul.injective
    apply Units.ext
    exact (algebraMap F M).injective h'
  · intro v
    have hfix : ∀ τ : Gal(M/F), τ ((Additive.toMul (α := Mˣ) v.1 : Mˣ) : M) =
        ((Additive.toMul (α := Mˣ) v.1 : Mˣ) : M) := by
      intro τ
      have := v.2 ⟨galRestrictScalars K F M τ, (range_galRestrictScalars K F M) ▸ ⟨τ, rfl⟩⟩
      exact congrArg (fun w => ((Additive.toMul (α := Mˣ) w : Mˣ) : M)) this
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hfix)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact (Additive.toMul (α := Mˣ) v.1).ne_zero hy.symm
    refine ⟨Additive.ofMul (Units.mk0 y hy0), Subtype.ext ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact hy
noncomputable def unitsInvariantsEquivTower :
    Additive Fˣ ≃ₗ[ULift.{u} ℤ]
      Representation.invariants ((galUnits.{u} K M).ρ.comp (galFixing K F M).subtype) :=
  LinearEquiv.ofBijective _ (unitsToInvariantsTower_bijective K F M)
noncomputable def galQuotientEquiv : Gal(M/K) ⧸ galFixing K F M ≃* Gal(F/K) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective M)
noncomputable def galQuotientCohomologyIso (n : ℕ) :
    groupCohomology (galUnits.{u} K F) n ≅
      groupCohomology ((galUnits.{u} K M).quotientToInvariants (galFixing K F M)) n :=
  groupCohomology.mapIso (galQuotientEquiv K F M).symm (unitsInvariantsEquivTower K F M) (fun g => by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) M g
    have hq : (galQuotientEquiv K F M).symm (AlgEquiv.restrictNormalHom F σ) =
        (σ : Gal(M/K) ⧸ galFixing K F M) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    rw [hq]
    refine LinearMap.ext fun x => Subtype.ext (additive_units_ext ?_)
    exact AlgEquiv.restrictNormal_commutes σ F ((Additive.toMul (α := Fˣ) x : Fˣ) : F)) n
end Tower
section Count
variable (K E F M : Type u) [Field K] [Field E] [Field F] [Field M] [Algebra K E] [Algebra K F]
  [Algebra K M] [Algebra E M] [Algebra F M] [IsScalarTower K E M] [IsScalarTower K F M]
  [Normal K E] [Normal K F] [FiniteDimensional K M] [IsGalois K M]
end Count
end GroundTheory.ProfCoh


