-- Prove2me | Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:15:23.022859+00:00
-- url     : https://prove2.me/theorems/19735238-45f8-5ddc-909e-3d841c32ef75
-- title:
--   SInvariant To Invariants Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for SInvariant To Invariants Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_d6.hex_10.Thm_GroundTheory_ProfCoh_divAbove_algebraMap
import Theorems.hex_bf.hex_ff.Thm_GroundTheory_ProfCoh_divAbove_apply
import Theorems.hex_aa.hex_89.Thm_GroundTheory_ProfCoh_exists_of_mem_sUnitsMax
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_cf.hex_dd.Thm_GroundTheory_ProfCoh_mem_placesOver_iff
import Theorems.hex_06.hex_5a.Thm_GroundTheory_ProfCoh_mem_sUnitsOf_iff_mem_unit
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_bb.hex_6b.Thm_GroundTheory_ProfCoh_sPicMk_eq_zero_iff
import Theorems.hex_1b.hex_72.Thm_GroundTheory_ProfCoh_sUnitsInvariantsEquiv_apply
import Theorems.hex_94.hex_f6.Thm_GroundTheory_ProfCoh_sUnitsKummerSequence_shortExact
import Theorems.hex_f5.hex_d4.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits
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
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
section Quot
variable (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
def sUnitsSubmodule : Submodule (ULift.{u} ℤ) (galUnits.{u} F (maxUnramifiedOutside F Ω S)) where
  carrier := {z | Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) z ∈ sUnitsMax F Ω S}
  add_mem' {a b} ha hb := by
    change Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) a *
      Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) b ∈ sUnitsMax F Ω S
    exact mul_mem ha hb
  zero_mem' := by
    change (1 : (maxUnramifiedOutside F Ω S)ˣ) ∈ sUnitsMax F Ω S
    exact one_mem _
  smul_mem' r z hz := by
    change Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) (r.down • z) ∈ sUnitsMax F Ω S
    rw [toMul_zsmul]
    exact zpow_mem hz _
theorem sUnitsSubmodule_le_comap (σ : galUnramifiedOutside F Ω S) :
    sUnitsSubmodule F Ω S ≤ (sUnitsSubmodule F Ω S).comap
      ((galUnits.{u} F (maxUnramifiedOutside F Ω S)).ρ σ) :=
  fun _ hz => galUnitsHom_mem_sUnitsOf (S := S) σ hz
noncomputable abbrev galUnitsModSUnits : Rep.{u} (ULift.{u} ℤ) (galUnramifiedOutside F Ω S) :=
  (galUnits.{u} F (maxUnramifiedOutside F Ω S)).quotient (sUnitsSubmodule F Ω S)
    (sUnitsSubmodule_le_comap F Ω S)
noncomputable def sUnitsQuotSequence :
    ShortComplex (Rep.{u} (ULift.{u} ℤ) (galUnramifiedOutside F Ω S)) :=
  ShortComplex.mk (sUnitsToUnits S (maxUnramifiedOutside F Ω S))
    (Rep.mkQ _ (sUnitsSubmodule F Ω S) (sUnitsSubmodule_le_comap F Ω S)) (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero _).2
        (show Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) _ ∈ sUnitsMax F Ω S from
          (Additive.toMul x).2))
theorem sUnitsQuotSequence_shortExact : (sUnitsQuotSequence F Ω S).ShortExact where
  exact := by
    apply shortComplex_exact_of_forall_exists
    intro x hx
    exact ⟨Additive.ofMul ⟨Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) x,
      (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 (sUnitsToUnits_injective S _)
  epi_g := (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
variable [IsGalois F Ω]
instance isDiscreteRep_sUnitsQuotSequence_X₁ : IsDiscreteRep (sUnitsQuotSequence F Ω S).X₁ :=
  inferInstanceAs (IsDiscreteRep (galSUnits S (maxUnramifiedOutside F Ω S)))
instance isDiscreteRep_sUnitsQuotSequence_X₂ : IsDiscreteRep (sUnitsQuotSequence F Ω S).X₂ :=
  inferInstanceAs (IsDiscreteRep (galUnits.{u} F (maxUnramifiedOutside F Ω S)))
instance isDiscreteRep_sUnitsQuotSequence_X₃ : IsDiscreteRep (sUnitsQuotSequence F Ω S).X₃ :=
  isDiscreteRep_quotient _ _ _
end Quot
section Phi
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
omit [IsGalois F Ω] in

theorem mk_mem_invariants_iff (x : (maxUnramifiedOutside F Ω S)ˣ) :
    (Rep.mkQ _ (sUnitsSubmodule F Ω S) (sUnitsSubmodule_le_comap F Ω S)).hom
        (Additive.ofMul x : Additive (maxUnramifiedOutside F Ω S)ˣ) ∈
      (galUnitsModSUnits F Ω S).ρ.invariants ↔ IsSInvariant S x :=
  forall_congr' fun _ => (Submodule.Quotient.eq _).trans Iff.rfl
noncomputable def sInvariantToInvariants :
    Additive (sInvariantSubgroup Ω S) →+ (galUnitsModSUnits F Ω S).ρ.invariants where
  toFun x := ⟨(Rep.mkQ _ (sUnitsSubmodule F Ω S) (sUnitsSubmodule_le_comap F Ω S)).hom
      (Additive.ofMul (Additive.toMul x : sInvariantSubgroup Ω S).1 :
        Additive (maxUnramifiedOutside F Ω S)ˣ),
    (mk_mem_invariants_iff S _).2 (Additive.toMul x).2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
omit [IsGalois F Ω] in
theorem sInvariantToInvariants_surjective : Function.Surjective (sInvariantToInvariants (Ω := Ω) S) := by
  rintro ⟨q, hq⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Additive.ofMul ⟨Additive.toMul (α := (maxUnramifiedOutside F Ω S)ˣ) z,
    (mk_mem_invariants_iff S _).1 hq⟩, rfl⟩
omit [IsGalois F Ω] in
theorem sInvariantToInvariants_eq_zero_iff (x : Additive (sInvariantSubgroup Ω S)) :
    sInvariantToInvariants S x = 0 ↔
      ((Additive.toMul x : sInvariantSubgroup Ω S) : (maxUnramifiedOutside F Ω S)ˣ) ∈ sUnitsMax F Ω S := by
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero _
theorem divAbove_eq_zero_of_mem {x : sInvariantSubgroup Ω S}
    (hx : (x : (maxUnramifiedOutside F Ω S)ˣ) ∈ sUnitsMax F Ω S) :
    divAbove S (Additive.ofMul x) = 0 := by
  ext v
  rw [divAbove_apply, Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨L, hf, hL, y, hy, hyx⟩ := exists_of_mem_sUnitsMax F Ω S hx
  have := NumberField.of_module_finite F L
  have hyL : (((x : (maxUnramifiedOutside F Ω S)ˣ) : maxUnramifiedOutside F Ω S) : Ω) ∈ L := by
    rw [← hyx]
    exact (y : L).2
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := L) v.1
  have h1 := valuation_eq_exp_ordAbove S x.2 hL hyL w (hw ▸ v.2)
  have hyy : (⟨_, hyL⟩ : L) = (y : L) :=
    Subtype.ext (congrArg (fun u : (maxUnramifiedOutside F Ω S)ˣ =>
      ((u : maxUnramifiedOutside F Ω S) : Ω)) hyx).symm
  have h2 := (mem_sUnitsOf_iff_mem_unit S).1 hy w (fun h => (hw ▸ v.2) (mem_placesOver_iff.1 h))
  rw [hyy, h2, hw] at h1
  have := congrArg WithZero.log h1
  simp only [WithZero.log_one, WithZero.log_exp] at this
  simp only [toMul_ofMul]
  omega
noncomputable def invariantsToSPic : (galUnitsModSUnits F Ω S).ρ.invariants →+ sPic S :=
  (QuotientAddGroup.lift (sInvariantToInvariants (Ω := Ω) S).ker ((sPicMk S).comp (divAbove S))
    (fun x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      have := divAbove_eq_zero_of_mem S
        ((sInvariantToInvariants_eq_zero_iff S x).1 (AddMonoidHom.mem_ker.1 hx))
      rw [ofMul_toMul] at this
      rw [this, map_zero])).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (sInvariantToInvariants_surjective (Ω := Ω) S)).symm.toAddMonoidHom
theorem invariantsToSPic_apply (x : Additive (sInvariantSubgroup Ω S)) :
    invariantsToSPic S (sInvariantToInvariants S x) = sPicMk S (divAbove S x) := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _
      (sInvariantToInvariants_surjective (Ω := Ω) S)).symm (sInvariantToInvariants S x) =
      (x : Additive (sInvariantSubgroup Ω S) ⧸ (sInvariantToInvariants (Ω := Ω) S).ker) :=
    (AddEquiv.symm_apply_eq _).2 rfl
  simp only [invariantsToSPic, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, h]
  rfl
noncomputable def invariantsToH1 :
    (galUnitsModSUnits F Ω S).ρ.invariants →+ cohomology (galSUnits S (maxUnramifiedOutside F Ω S)) 1 :=
  (δ (sUnitsQuotSequence_shortExact F Ω S) 0 1 rfl).hom.toAddMonoidHom.comp
    (H0Iso (sUnitsQuotSequence F Ω S).X₃).inv.hom.toAddMonoidHom
theorem invariantsToH1_surjective : Function.Surjective (invariantsToH1 (Ω := Ω) S) := fun x =>
  exists_δ_H0Iso_inv_eq (sUnitsQuotSequence_shortExact F Ω S)
    (subsingleton_cohomology_one_galUnits (K := F) (L := maxUnramifiedOutside F Ω S)) x
theorem invariantsToH1_eq_zero_iff (q : (galUnitsModSUnits F Ω S).ρ.invariants) :
    invariantsToH1 S q = 0 ↔ ∃ a : Fˣ,
      sInvariantToInvariants S (Additive.ofMul ⟨_, map_algebraMap_mem_sInvariantSubgroup (Ω := Ω) S a⟩) = q := by
  refine (δ_H0Iso_inv_eq_zero_iff (sUnitsQuotSequence_shortExact F Ω S) q).trans ?_
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨a, rfl⟩ := unitsToInvariants_surjective F (maxUnramifiedOutside F Ω S) w
    exact ⟨Additive.toMul a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨unitsToInvariants F (maxUnramifiedOutside F Ω S) (Additive.ofMul a), rfl⟩
end Phi
section H1
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
noncomputable def h1SUnitsToSPic :
    cohomology (galSUnits S (maxUnramifiedOutside F Ω S)) 1 →+ sPic S :=
  (QuotientAddGroup.lift (invariantsToH1 (Ω := Ω) S).ker (invariantsToSPic S) (fun q hq => by
      obtain ⟨a, rfl⟩ := (invariantsToH1_eq_zero_iff S q).1 (AddMonoidHom.mem_ker.1 hq)
      rw [AddMonoidHom.mem_ker, invariantsToSPic_apply, divAbove_algebraMap]
      exact (sPicMk_eq_zero_iff S _).2 ⟨a, rfl⟩)).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (invariantsToH1_surjective (Ω := Ω) S)).symm.toAddMonoidHom
variable [IsSepClosed Ω]
end H1
section KummerPic
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
  (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal)
instance isDiscreteRep_sUnitsKummerSequence_X₁ :
    IsDiscreteRep (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).X₁ :=
  inferInstanceAs (IsDiscreteRep (galRootsOfUnity.{u} F (maxUnramifiedOutside F Ω S) n))
instance isDiscreteRep_sUnitsKummerSequence_X₂ :
    IsDiscreteRep (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).X₂ :=
  inferInstanceAs (IsDiscreteRep (galSUnits S (maxUnramifiedOutside F Ω S)))
instance isDiscreteRep_sUnitsKummerSequence_X₃ :
    IsDiscreteRep (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).X₃ :=
  inferInstanceAs (IsDiscreteRep (galSUnits S (maxUnramifiedOutside F Ω S)))
include hnS
noncomputable def kummerSUnitsHom :
    Additive (S.unit F) →+ cohomology (galRootsOfUnity.{u} F (maxUnramifiedOutside F Ω S) n) 1 :=
  ((δ (sUnitsKummerSequence_shortExact (Ω := Ω) S n hnS) 0 1 rfl).hom.toAddMonoidHom.comp
    (H0Iso (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).X₃).inv.hom.toAddMonoidHom).comp
    (sUnitsToInvariants S (maxUnramifiedOutside F Ω S))
noncomputable def kummerPicHom :
    cohomology (galRootsOfUnity.{u} F (maxUnramifiedOutside F Ω S) n) 1 →+ sPic S :=
  (h1SUnitsToSPic (Ω := Ω) S).comp
    (cohomologyMap (sUnitsKummerSequence S (maxUnramifiedOutside F Ω S) n).f 1).hom.toAddMonoidHom
end KummerPic
section BaseChange
variable {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field E]
  [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
end BaseChange
end GroundTheory.ProfCoh


