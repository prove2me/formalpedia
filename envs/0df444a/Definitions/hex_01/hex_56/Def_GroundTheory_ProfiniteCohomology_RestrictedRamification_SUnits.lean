-- Prove2me | Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:49:02.280154+00:00
-- url     : https://prove2.me/theorems/0156ad8d-83c1-5232-88f3-312e679efa73
-- title:
--   SUnits
-- statement:
--   Definitions and structural lemmas for SUnits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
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
section Valuation
theorem valuation_le_one_of_isIntegral {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    (w : Valuation L (WithZero (Multiplicative ℤ))) (hR : ∀ r : R, w (algebraMap R L r) ≤ 1)
    {x : L} (hx : IsIntegral R x) : w x ≤ 1 := by
  let f : R →+* w.integer := (algebraMap R L).codRestrict w.integer hR
  have hx' : IsIntegral w.integer (RingHom.id L x) :=
    IsIntegral.map_of_comp_eq f (RingHom.id L) (by ext r; rfl) hx
  exact (Valuation.integer.integers w).mem_of_integral hx'
end Valuation
section Compare
variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
def underPlace (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) :=
  ⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩
instance liesOver_underPlace (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.LiesOver (underPlace (F := F) w).asIdeal :=
  ⟨rfl⟩
end Compare
section Invariants
variable {F : Type u} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
variable (E : Type u) [Field E] [Algebra F E]
theorem isIntegral_algebraMap_of_mem_integer {c : F} (hc : c ∈ S.integer F) :
    IsIntegral (S.integer F) (algebraMap F E c) :=
  isIntegral_algebraMap (x := (⟨c, hc⟩ : S.integer F))
theorem isIntegral_of_isIntegral_algebraMap {c : F}
    (hc : IsIntegral (S.integer F) (algebraMap F E c)) : IsIntegral (S.integer F) c :=
  (isIntegral_algHom_iff ((Algebra.ofId F E).restrictScalars (S.integer F))
    (algebraMap F E).injective).1 hc
theorem mem_integer_of_isIntegral {c : F} (hc : IsIntegral (S.integer F) c) : c ∈ S.integer F :=
  fun v _ => valuation_le_one_of_isIntegral (v.valuation F) (fun r => r.2 v ‹_›) hc
variable {E} in

theorem map_mem_sUnitsOf_iff {a : Fˣ} :
    Units.map (algebraMap F E : F →* E) a ∈ sUnitsOf S E ↔ a ∈ S.unit F := by
  constructor
  · intro h v hv
    have h1 : (a : F) ∈ S.integer F :=
      mem_integer_of_isIntegral S (isIntegral_of_isIntegral_algebraMap S E h.1)
    have h2 : ((a⁻¹ : Fˣ) : F) ∈ S.integer F := by
      refine mem_integer_of_isIntegral S (isIntegral_of_isIntegral_algebraMap S E ?_)
      have := h.2
      rwa [← map_inv] at this
    refine eq_one_of_one_le_mul_left (h1 v hv) (h2 v hv) (Eq.ge ?_)
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  · intro h
    refine ⟨isIntegral_algebraMap_of_mem_integer S E fun v hv => (h v hv).le, ?_⟩
    rw [← map_inv]
    exact isIntegral_algebraMap_of_mem_integer S E fun v hv => (inv_mem h v hv).le
def sUnitsToInvariants : Additive (S.unit F) →+ (galSUnits S E).ρ.invariants where
  toFun a := ⟨Additive.ofMul ⟨Units.map (algebraMap F E : F →* E) (Additive.toMul a : S.unit F),
      (map_mem_sUnitsOf_iff S).2 (Additive.toMul a).2⟩, fun σ =>
    Additive.toMul.injective (Subtype.ext (Units.ext (σ.commutes _)))⟩
  map_zero' := Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext (map_one _))))
  map_add' _ _ := Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext (map_mul _ _ _))))
@[simp]
theorem coe_sUnitsToInvariants_apply (a : Additive (S.unit F)) :
    (((Additive.toMul (α := sUnitsOf S E) (sUnitsToInvariants S E a).1 : sUnitsOf S E) : Eˣ) : E) =
      algebraMap F E ((Additive.toMul a : S.unit F) : Fˣ) :=
  rfl
theorem sUnitsToInvariants_injective : Function.Injective (sUnitsToInvariants S E) := by
  intro a b h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact (algebraMap F E).injective (congrArg (fun v : (galSUnits S E).ρ.invariants =>
    (((Additive.toMul (α := sUnitsOf S E) v.1 : sUnitsOf S E) : Eˣ) : E)) h)
theorem sUnitsToInvariants_surjective [IsGalois F E] :
    Function.Surjective (sUnitsToInvariants S E) := by
  intro v
  let u : Eˣ := ((Additive.toMul (α := sUnitsOf S E) v.1 : sUnitsOf S E) : Eˣ)
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (u : E)).2 fun σ =>
    congrArg (fun w : Additive (sUnitsOf S E) =>
      (((Additive.toMul w : sUnitsOf S E) : Eˣ) : E)) (v.2 σ)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact u.ne_zero ha.symm
  have hmap : Units.map (algebraMap F E : F →* E) (Units.mk0 a ha0) = u := Units.ext ha
  have hS : Units.mk0 a ha0 ∈ S.unit F := by
    rw [← map_mem_sUnitsOf_iff S (E := E), hmap]
    exact (Additive.toMul (α := sUnitsOf S E) v.1).2
  exact ⟨Additive.ofMul ⟨Units.mk0 a ha0, hS⟩,
    Subtype.ext (Additive.toMul.injective (Subtype.ext hmap))⟩
noncomputable def sUnitsInvariantsEquiv [IsGalois F E] :
    Additive (S.unit F) ≃+ (galSUnits S E).ρ.invariants :=
  AddEquiv.ofBijective (sUnitsToInvariants S E)
    ⟨sUnitsToInvariants_injective S E, sUnitsToInvariants_surjective S E⟩
noncomputable def h0SUnitsEquiv [IsGalois F E] :
    cohomology (galSUnits S E) 0 ≃+ Additive (S.unit F) :=
  (H0Iso (galSUnits S E)).toLinearEquiv.toAddEquiv.trans (sUnitsInvariantsEquiv S E).symm
end Invariants
section Max
variable (F : Type u) [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsGalois F Ω]
end Max
section Roots
variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsGalois F Ω]
variable [IsSepClosed Ω]
end Roots
end GroundTheory.ProfCoh


