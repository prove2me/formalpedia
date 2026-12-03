-- Prove2me | Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
-- name    : GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:08:06.866156+00:00
-- url     : https://prove2.me/theorems/5727b4e1-2508-5c1e-b603-0532afb6f893
-- title:
--   Is Zero Group Cohomology Quotient To Invariants Gal Add
-- statement:
--   Definitions and structural lemmas for Is Zero Group Cohomology Quotient To Invariants Gal Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_68.hex_fe.Thm_GroundTheory_ProfCoh_invariantsGalAddEquiv_quotientToInvariants
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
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
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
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
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
section ULiftInt
def uliftIntLinearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    A ≃ₗ[ULift.{u} ℤ] B :=
  { uliftIntLinearMap.{u} e.toAddMonoidHom with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }
@[simp]
theorem uliftIntLinearEquiv_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (x : A) : uliftIntLinearEquiv.{u} e x = e x :=
  rfl
end ULiftInt
section Profinite
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
end Profinite
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
section Additive
variable [IsGalois K L]
noncomputable def groupCohomologyQuotientGalAddIso (U : OpenNormalSubgroup Gal(L/K)) (n : ℕ) :
    groupCohomology ((galAdd K L).quotientToInvariants (U : Subgroup Gal(L/K))) n ≅
      groupCohomology (galAdd K (fixedField (U : Subgroup Gal(L/K)))) n :=
  groupCohomology.mapIso (quotientEquivGal U) (invariantsGalAddEquiv U)
    (fun q => LinearMap.ext fun x => invariantsGalAddEquiv_quotientToInvariants U q x) n
end Additive
section Units
variable (H : Subgroup Gal(L/K))
theorem mem_fixedField_of_mem_invariants_galUnits {v : Additive Lˣ}
    (hv : v ∈ Representation.invariants ((galUnits.{u} K L).ρ.comp H.subtype)) :
    ((Additive.toMul v : Lˣ) : L) ∈ fixedField H :=
  (mem_fixedField_iff _ _).2 fun σ hσ =>
    congrArg (fun w : Additive Lˣ => ((Additive.toMul w : Lˣ) : L)) (hv ⟨σ, hσ⟩)
noncomputable def invariantsGalUnitsAddEquiv :
    Representation.invariants ((galUnits.{u} K L).ρ.comp H.subtype) ≃+
      Additive (fixedField H)ˣ where
  toFun v := Additive.ofMul (Units.mk0 ⟨_, mem_fixedField_of_mem_invariants_galUnits H v.2⟩
    fun h => (Additive.toMul (α := Lˣ) v.1).ne_zero (congrArg Subtype.val h))
  invFun y := ⟨Additive.ofMul (Units.map ((algebraMap (fixedField H) L : _ →+* L) : _ →* L)
      (Additive.toMul y)), fun σ => Additive.toMul.injective (Units.ext
        ((mem_fixedField_iff _ _).1 ((Additive.toMul y : (fixedField H)ˣ) : fixedField H).2
          σ σ.2))⟩
  left_inv _ := Subtype.ext (Additive.toMul.injective (Units.ext rfl))
  right_inv _ := Additive.toMul.injective (Units.ext (Subtype.ext rfl))
  map_add' _ _ := Additive.toMul.injective (Units.ext (Subtype.ext rfl))
@[simp]
theorem coe_invariantsGalUnitsAddEquiv_apply
    (v : Representation.invariants ((galUnits.{u} K L).ρ.comp H.subtype)) :
    (((Additive.toMul (invariantsGalUnitsAddEquiv H v) : (fixedField H)ˣ) : fixedField H) : L) =
      ((Additive.toMul (α := Lˣ) v.1 : Lˣ) : L) :=
  rfl
variable [IsGalois K L]
theorem invariantsGalUnitsAddEquiv_quotientToInvariants (U : OpenNormalSubgroup Gal(L/K))
    (q : Gal(L/K) ⧸ (U : Subgroup Gal(L/K)))
    (v : Representation.invariants ((galUnits.{u} K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
    invariantsGalUnitsAddEquiv (U : Subgroup Gal(L/K))
        (((galUnits.{u} K L).quotientToInvariants (U : Subgroup Gal(L/K))).ρ q v) =
      (galUnits.{u} K (fixedField (U : Subgroup Gal(L/K)))).ρ (quotientEquivGal U q)
        (invariantsGalUnitsAddEquiv (U : Subgroup Gal(L/K)) v) := by
  induction q using QuotientGroup.induction_on with
  | H σ =>
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    exact (quotientEquivGal_mk_apply U σ
      ⟨_, mem_fixedField_of_mem_invariants_galUnits (U : Subgroup Gal(L/K)) v.2⟩).symm
noncomputable def groupCohomologyQuotientGalUnitsIso (U : OpenNormalSubgroup Gal(L/K)) (n : ℕ) :
    groupCohomology ((galUnits.{u} K L).quotientToInvariants (U : Subgroup Gal(L/K))) n ≅
      groupCohomology (galUnits.{u} K (fixedField (U : Subgroup Gal(L/K)))) n :=
  groupCohomology.mapIso (quotientEquivGal U)
    (uliftIntLinearEquiv (invariantsGalUnitsAddEquiv (U : Subgroup Gal(L/K))))
    (fun q => LinearMap.ext fun v => invariantsGalUnitsAddEquiv_quotientToInvariants U q v) n
end Units
section Hilbert90
variable [IsGalois K L]
end Hilbert90
section SeparableClosure
variable (K) (Ksep : Type u) [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
end SeparableClosure
end GroundTheory.ProfCoh


