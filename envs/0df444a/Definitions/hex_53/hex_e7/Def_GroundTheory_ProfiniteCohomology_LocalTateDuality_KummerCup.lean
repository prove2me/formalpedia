-- Prove2me | Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
-- name    : GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:11:03.830839+00:00
-- url     : https://prove2.me/theorems/53e719a6-34fe-57a2-ab9a-b891c773adfb
-- title:
--   Kummer Cup
-- statement:
--   Definitions and structural lemmas for Kummer Cup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean

import Mathlib
import Theorems.hex_42.hex_0d.Thm_GroundTheory_ProfCoh_isZero_cohomology_one_galUnits
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Theorems.hex_99.hex_70.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_mk
import Theorems.hex_2c.hex_10.Thm_GroundTheory_Brauer_CrossedProduct_basis_apply
import Theorems.hex_29.hex_77.Thm_GroundTheory_Brauer_CrossedProduct_toMatrix_incl
import Theorems.hex_1b.hex_d4.Thm_GroundTheory_Brauer_CrossedProduct_toMatrix_u
import Theorems.hex_b6.hex_bc.Thm_GroundTheory_Brauer_H2mul_coe_relBrauerEquiv
import Theorems.hex_f8.hex_e4.Thm_GroundTheory_Brauer_H2mul_coe_toRelBrauer
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Brauer_H2mul_mulEquivH2_mk
import Theorems.hex_55.hex_65.Thm_GroundTheory_Brauer_H2mul_toBrauerHom_apply
import Theorems.hex_ff.hex_04.Thm_GroundTheory_Brauer_H2mul_toBrauer_mk
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_da.hex_84.Thm_GroundTheory_Brauer_baseChangeTensor_tmul
import Theorems.hex_80.hex_f2.Thm_GroundTheory_Brauer_degree_baseChangeCSA
import Theorems.hex_4f.hex_ed.Thm_GroundTheory_Brauer_degree_matrixCSA
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Brauer_degree_tensorCSA
import Theorems.hex_b9.hex_1b.Thm_GroundTheory_Brauer_galUnitsRestrictScalars_hom_apply
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_4b.hex_79.Thm_GroundTheory_LocalField_mem_invariants
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_18.hex_3f.Thm_GroundTheory_ProfCoh_coe_coe_invariantsToQuotient
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_72.hex_78.Thm_GroundTheory_ProfCoh_coe_galTowerKerEquiv_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_48.hex_c7.Thm_GroundTheory_ProfCoh_coe_unitsInvariant
import Theorems.hex_a7.hex_27.Thm_GroundTheory_ProfCoh_coe_unitsOfLE_hom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_19.hex_ca.Thm_GroundTheory_ProfCoh_evalCharacterEquiv_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_4b.hex_79.Thm_GroundTheory_ProfCoh_isLocallyConstant_zmodCocycleHom
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_30.hex_1e.Thm_GroundTheory_ProfCoh_unitsResHom_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_67.hex_3b.Thm_GroundTheory_ProfCoh_unitsTowerHom_hom_apply
import Theorems.hex_6f.hex_af.Thm_GroundTheory_ProfCoh_zmodCocycleHom_mul
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
namespace GroundTheory.ProfCoh.KummerCupSupport
open CategoryTheory CategoryTheory.Limits MonoidalCategory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
universe u
noncomputable section
section General

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in

theorem shortComplex_exact_of_forall_exists (S : ShortComplex (Rep.{u} k G))
    (h : ∀ x₂ : S.X₂, S.g.hom x₂ = 0 → ∃ x₁ : S.X₁, S.f.hom x₁ = x₂) : S.Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)),
    ShortComplex.moduleCat_exact_iff]
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] in

theorem nsmul_id_hom_apply (A : Rep.{u} k G) (m : ℕ) (x : A) : (m • 𝟙 A).hom x = m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, Rep.add_hom, Representation.IntertwiningMap.coe_add,
      Pi.add_apply, ih, succ_nsmul]; rfl

@[reassoc]
theorem cocyclesIso₀_hom_comp_f (A : Rep.{u} k G) [IsDiscreteRep A] :
    (cocyclesIso₀ A).hom ≫ (shortComplexH0 A).f = (cochainsComplex A).iCycles 0 := by
  rw [cocyclesIso₀, KernelFork.mapIsoOfIsLimit_hom]
  exact (KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)

theorem shortComplexH0_f_H0Iso_hom (A : Rep.{u} k G) [IsDiscreteRep A] (y : cohomology A 0) :
    (shortComplexH0 A).f.hom ((H0Iso A).hom.hom y) =
      ((cochainsComplex A).iCycles 0).hom ((cochainsComplex A).isoHomologyπ₀.inv.hom y) :=
  congrArg (fun φ => φ.hom ((cochainsComplex A).isoHomologyπ₀.inv.hom y))
    (cocyclesIso₀_hom_comp_f A)

theorem H0Iso_inv_hom_apply (A : Rep.{u} k G) [IsDiscreteRep A] (y : cohomology A 0) :
    (H0Iso A).inv.hom ((H0Iso A).hom.hom y) = y :=
  congrArg (fun φ => φ.hom y) (H0Iso A).hom_inv_id

theorem H0Iso_hom_inv_apply (A : Rep.{u} k G) [IsDiscreteRep A] (v : A.ρ.invariants) :
    (H0Iso A).hom.hom ((H0Iso A).inv.hom v) = v :=
  congrArg (fun φ => φ.hom v) (H0Iso A).inv_hom_id

theorem cohomologyMap_zero_comp_H0Iso_hom {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (f : A ⟶ B) :
    cohomologyMap f 0 ≫ (H0Iso B).hom = (H0Iso A).hom ≫ (Rep.invariantsFunctor k G).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply (ModuleCat.mono_iff_injective (shortComplexH0 B).f).1 inferInstance
  change (shortComplexH0 B).f.hom ((H0Iso B).hom.hom ((cohomologyMap f 0).hom x)) =
    (shortComplexH0 B).f.hom (((Rep.invariantsFunctor k G).map f).hom ((H0Iso A).hom.hom x))
  rw [shortComplexH0_f_H0Iso_hom]
  have e1 := congrArg (fun φ => φ.hom x)
    (CochainComplex.isoHomologyπ₀_inv_naturality (cochainsMap f))
  have e2 := congrArg (fun φ => φ.hom ((cochainsComplex A).isoHomologyπ₀.inv.hom x))
    (HomologicalComplex.cyclesMap_i (cochainsMap f) 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
  change ((cochainsComplex B).iCycles 0).hom ((cochainsComplex B).isoHomologyπ₀.inv.hom
    ((HomologicalComplex.homologyMap (cochainsMap f) 0).hom x)) = _
  exact (congrArg ((cochainsComplex B).iCycles 0).hom e1).trans (e2.trans
    (congrArg ((cochainsMap f).f 0).hom (shortComplexH0_f_H0Iso_hom A x).symm))

theorem cohomologyMap_zero_H0Iso_inv {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (f : A ⟶ B) (v : A.ρ.invariants) :
    (cohomologyMap f 0).hom ((H0Iso A).inv.hom v) =
      (H0Iso B).inv.hom (((Rep.invariantsFunctor k G).map f).hom v) := by
  have h := congrArg (fun φ => φ.hom ((H0Iso A).inv.hom v))
    (cohomologyMap_zero_comp_H0Iso_hom f)
  change (H0Iso B).hom.hom ((cohomologyMap f 0).hom ((H0Iso A).inv.hom v)) =
    ((Rep.invariantsFunctor k G).map f).hom ((H0Iso A).hom.hom ((H0Iso A).inv.hom v)) at h
  rw [H0Iso_hom_inv_apply] at h
  rw [← h, H0Iso_inv_hom_apply]

section LongExact

variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (hS : S.ShortExact)

theorem exists_δ_H0Iso_inv_eq (h1 : Subsingleton (cohomology S.X₂ 1)) (x : cohomology S.X₁ 1) :
    ∃ v : S.X₃.ρ.invariants, (δ hS 0 1 rfl).hom ((H0Iso S.X₃).inv.hom v) = x := by
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS 0 1 rfl) x
    (h1.elim _ _)
  exact ⟨(H0Iso S.X₃).hom.hom y,
    (congrArg (δ hS 0 1 rfl).hom (H0Iso_inv_hom_apply S.X₃ y)).trans hy⟩

theorem δ_H0Iso_inv_eq_zero_iff (v : S.X₃.ρ.invariants) :
    (δ hS 0 1 rfl).hom ((H0Iso S.X₃).inv.hom v) = 0 ↔
      ∃ w : S.X₂.ρ.invariants, ((Rep.invariantsFunctor k G).map S.g).hom w = v := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₃ hS 0 1 rfl) _ h
    refine ⟨(H0Iso S.X₂).hom.hom z, ?_⟩
    have e := congrArg (fun φ => φ.hom z) (cohomologyMap_zero_comp_H0Iso_hom S.g)
    change (H0Iso S.X₃).hom.hom ((cohomologyMap S.g 0).hom z) =
      ((Rep.invariantsFunctor k G).map S.g).hom ((H0Iso S.X₂).hom.hom z) at e
    rw [← e]
    exact (congrArg (H0Iso S.X₃).hom.hom hz).trans (H0Iso_hom_inv_apply S.X₃ v)
  · rintro ⟨w, rfl⟩
    rw [← cohomologyMap_zero_H0Iso_inv]
    exact congrArg (fun φ => φ.hom ((H0Iso S.X₂).inv.hom w)) (comp_δ hS 0 1 rfl)

include hS in

theorem cohomologyMap_f_injective_of_subsingleton (i : ℕ)
    (h : Subsingleton (cohomology S.X₃ i)) : Function.Injective (cohomologyMap S.f (i + 1)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS i (i + 1) rfl) x
    hx
  rw [← hy, Subsingleton.elim y 0]
  exact map_zero _

theorem cohomologyMap_g_cohomologyMap_f_apply (i : ℕ) (x : cohomology S.X₁ i) :
    (cohomologyMap S.g i).hom ((cohomologyMap S.f i).hom x) = 0 :=
  congrArg (fun φ => φ.hom x) (cohomologyMap_f_comp_g (S := S) i)

end LongExact

end General

section Sequence
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable (n : ℕ)

theorem kummerSequence_exact : (kummerSequence K L n).Exact := by
  refine shortComplex_exact_of_forall_exists _ fun x hx => ?_
  have hx' : n • (x : Additive Lˣ) = 0 := (nsmul_id_hom_apply (galUnits.{u} K L) n x).symm.trans hx
  have h : (Additive.toMul (α := Lˣ) x) ^ n = 1 := congrArg Additive.toMul hx'
  exact ⟨(Additive.ofMul (⟨Additive.toMul (α := Lˣ) x, (mem_rootsOfUnity n _).2 h⟩ :
    rootsOfUnity n L) : Additive (rootsOfUnity n L)), rfl⟩

theorem rootsOfUnityToUnits_injective :
    Function.Injective (rootsOfUnityToUnits K L n).hom := fun _ _ h =>
  Additive.toMul.injective (Subtype.ext (congrArg (Additive.toMul (α := Lˣ)) h))

theorem nsmul_id_galUnits_surjective [IsSepClosed L] (hn : (n : L) ≠ 0) :
    Function.Surjective (n • 𝟙 (galUnits.{u} K L)).hom := by
  have : NeZero (n : L) := ⟨hn⟩
  intro y
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq ((Additive.toMul (α := Lˣ) y : Lˣ) : L) n
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hz
    exact (Additive.toMul (α := Lˣ) y).ne_zero hz.symm
  refine ⟨(Additive.ofMul (Units.mk0 z hz0) : Additive Lˣ), ?_⟩
  refine (nsmul_id_hom_apply (galUnits.{u} K L) n _).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  change ((Units.mk0 z hz0 ^ n : Lˣ) : L) = _
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  exact hz

theorem kummerSequence_shortExact_of_ne_zero [IsSepClosed L] (hn : (n : L) ≠ 0) :
    (kummerSequence K L n).ShortExact where
  exact := kummerSequence_exact n
  mono_f := (Rep.mono_iff_injective _).2 (rootsOfUnityToUnits_injective n)
  epi_g := (Rep.epi_iff_surjective _).2 (nsmul_id_galUnits_surjective n hn)

theorem kummerSequence_shortExact [IsSepClosure K L] (hn : (n : K) ≠ 0) :
    (kummerSequence K L n).ShortExact := by
  have : IsSepClosed L := IsSepClosure.sep_closed K
  refine kummerSequence_shortExact_of_ne_zero n ?_
  rw [← map_natCast (algebraMap K L)]
  exact (map_ne_zero (algebraMap K L)).2 hn

end Sequence
section Restriction

variable (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F' Ω] [Algebra F Ω]
  [IsScalarTower F F' Ω]

theorem continuous_restrictScalarsHom_of_tower :
    Continuous (AlgEquiv.restrictScalarsHom F : (Ω ≃ₐ[F'] Ω) →* (Ω ≃ₐ[F] Ω)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨S, hS, hSs⟩ := (krullTopology_mem_nhds_one_iff F Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  let b := Module.finBasis F S
  let T : Set Ω := Set.range fun i => (b i : Ω)
  refine ⟨IntermediateField.adjoin F' T, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact ((IsIntegral.of_finite F (b i)).map S.val).tower_top
  · intro σ hσ
    apply hSs
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    have hT : ∀ i, (AlgEquiv.restrictScalarsHom F σ) (b i : Ω) = b i := fun i =>
      hσ _ (IntermediateField.subset_adjoin F' T ⟨i, rfl⟩)
    have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω) := by
      calc x = S.val (∑ i, b.repr ⟨x, hx⟩ i • b i) := by rw [b.sum_repr]; rfl
        _ = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => map_smul S.val _ _
    rw [hx', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT]

end Restriction
section Open

variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsGalois K Ksep]

theorem fixingSubgroup_fixedField_openSubgroup (U : OpenSubgroup Gal(Ksep/K)) :
    (fixedField (U : Subgroup Gal(Ksep/K))).fixingSubgroup = U :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup Gal(Ksep/K)), U.isClosed⟩

instance finiteDimensional_fixedField_openSubgroup (U : OpenSubgroup Gal(Ksep/K)) :
    FiniteDimensional K (fixedField (U : Subgroup Gal(Ksep/K))) :=
  (InfiniteGalois.isOpen_iff_finite _).1 (by
    rw [fixingSubgroup_fixedField_openSubgroup]
    exact U.isOpen)

theorem index_openSubgroup (U : OpenSubgroup Gal(Ksep/K)) :
    (U : Subgroup Gal(Ksep/K)).index = Module.finrank K (fixedField (U : Subgroup Gal(Ksep/K))) := by
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField_openSubgroup]

omit [IsGalois K Ksep] in

theorem fixedField_le_fixedField {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U) :
    fixedField (U : Subgroup Gal(Ksep/K)) ≤ fixedField (V : Subgroup Gal(Ksep/K)) :=
  fun _ hx => (mem_fixedField_iff _ _).2 fun σ hσ => (mem_fixedField_iff _ _).1 hx σ (h hσ)

theorem relIndex_eq_finrank {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U) :
    letI := (IntermediateField.inclusion (fixedField_le_fixedField h)).toRingHom.toAlgebra
    (V : Subgroup Gal(Ksep/K)).relIndex U =
      Module.finrank (fixedField (U : Subgroup Gal(Ksep/K))) (fixedField (V : Subgroup Gal(Ksep/K))) := by
  let _ := (IntermediateField.inclusion (fixedField_le_fixedField h)).toRingHom.toAlgebra
  have : IsScalarTower K (fixedField (U : Subgroup Gal(Ksep/K)))
      (fixedField (V : Subgroup Gal(Ksep/K))) := IsScalarTower.of_algebraMap_eq' rfl
  have h1 := Subgroup.relIndex_mul_index (show (V : Subgroup Gal(Ksep/K)) ≤ U from h)
  rw [index_openSubgroup, index_openSubgroup, ← Module.finrank_mul_finrank K
    (fixedField (U : Subgroup Gal(Ksep/K))) (fixedField (V : Subgroup Gal(Ksep/K))), mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1

def galFixedFieldToOpen (U : OpenSubgroup Gal(Ksep/K)) :
    Gal(Ksep/fixedField (U : Subgroup Gal(Ksep/K))) →* (U : Subgroup Gal(Ksep/K)) :=
  (AlgEquiv.restrictScalarsHom K).codRestrict (U : Subgroup Gal(Ksep/K)) fun σ =>
    (fixingSubgroup_fixedField_openSubgroup U).le
      ((mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩)

@[simp]
theorem coe_galFixedFieldToOpen_apply (U : OpenSubgroup Gal(Ksep/K))
    (σ : Gal(Ksep/fixedField (U : Subgroup Gal(Ksep/K)))) (x : Ksep) :
    ((galFixedFieldToOpen U σ : Gal(Ksep/K)) : Ksep → Ksep) x = σ x :=
  rfl

theorem continuous_galFixedFieldToOpen (U : OpenSubgroup Gal(Ksep/K)) :
    Continuous (galFixedFieldToOpen U) :=
  (continuous_restrictScalarsHom_of_tower K (fixedField (U : Subgroup Gal(Ksep/K))) Ksep).subtype_mk _

theorem galFixedFieldToOpen_bijective (U : OpenSubgroup Gal(Ksep/K)) :
    Function.Bijective (galFixedFieldToOpen U) := by
  refine ⟨fun σ τ h => AlgEquiv.ext fun x => ?_, fun τ => ?_⟩
  · exact congrArg (fun ρ : (U : Subgroup Gal(Ksep/K)) => (ρ : Gal(Ksep/K)) x) h
  · have hτ : (τ : Gal(Ksep/K)) ∈ (fixedField (U : Subgroup Gal(Ksep/K))).fixingSubgroup :=
      (fixingSubgroup_fixedField_openSubgroup U).ge τ.2
    refine ⟨fixingSubgroupEquiv _ ⟨τ, hτ⟩, Subtype.ext (AlgEquiv.ext fun x => rfl)⟩

noncomputable def galFixedFieldEquivOpen (U : OpenSubgroup Gal(Ksep/K)) :
    Gal(Ksep/fixedField (U : Subgroup Gal(Ksep/K))) ≃* (U : Subgroup Gal(Ksep/K)) :=
  MulEquiv.ofBijective (galFixedFieldToOpen U) (galFixedFieldToOpen_bijective U)

theorem galFixedFieldEquivOpen_toMonoidHom (U : OpenSubgroup Gal(Ksep/K)) :
    (galFixedFieldEquivOpen U).toMonoidHom = galFixedFieldToOpen U :=
  rfl

theorem continuous_galFixedFieldEquivOpen (U : OpenSubgroup Gal(Ksep/K)) :
    Continuous (galFixedFieldEquivOpen U).toMonoidHom :=
  continuous_galFixedFieldToOpen U

theorem continuous_galFixedFieldEquivOpen_symm (U : OpenSubgroup Gal(Ksep/K)) :
    Continuous (galFixedFieldEquivOpen U).symm.toMonoidHom := by
  have : IsGalois (fixedField (U : Subgroup Gal(Ksep/K))) Ksep :=
    IsGalois.tower_top_of_isGalois K _ Ksep
  exact (Continuous.homeoOfEquivCompactToT2 (f := (galFixedFieldEquivOpen U).toEquiv)
    (continuous_galFixedFieldToOpen U)).symm.continuous

instance isDiscreteRep_res_openSubgroup_galUnits (U : OpenSubgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) :=
  isDiscreteRep_res_subtype _ _

noncomputable def galUnitsOpenHom (U : OpenSubgroup Gal(Ksep/K)) :
    Rep.res (galFixedFieldEquivOpen U).toMonoidHom
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) ⟶
      galUnits.{0} (fixedField (U : Subgroup Gal(Ksep/K))) Ksep :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive Ksepˣ) (B := Additive Ksepˣ) (AddMonoidHom.id _),
    fun σ => by
      ext x
      rfl⟩

theorem galUnitsOpenHom_bijective (U : OpenSubgroup Gal(Ksep/K)) :
    Function.Bijective (galUnitsOpenHom U).hom :=
  Function.bijective_id

noncomputable def openCohomologyIso (U : OpenSubgroup Gal(Ksep/K)) (n : ℕ) :
    cohomology (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) n ≅
      cohomology (galUnits.{0} (fixedField (U : Subgroup Gal(Ksep/K))) Ksep) n :=
  haveI := isIso_cohomologyMapAlong_of_mulEquiv (galFixedFieldEquivOpen U)
    (continuous_galFixedFieldEquivOpen U) (continuous_galFixedFieldEquivOpen_symm U)
    (galUnitsOpenHom U) (galUnitsOpenHom_bijective U) n
  asIso (cohomologyMapAlong (galFixedFieldEquivOpen U).toMonoidHom
    (continuous_galFixedFieldEquivOpen U) (galUnitsOpenHom U) n)

theorem isZero_H1_open (U : OpenSubgroup Gal(Ksep/K)) :
    Limits.IsZero (cohomology (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) 1) :=
  (isZero_cohomology_one_galUnits (K := fixedField (U : Subgroup Gal(Ksep/K))) (L := Ksep)).of_iso
    (openCohomologyIso U 1)

end Open
section Kummer

variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]

theorem nonempty_addEquiv_galRootsOfUnity {n : ℕ} (hn : (n : K) ≠ 0) :
    Nonempty (galRootsOfUnity.{0} K Ksep n ≃+ ZMod n) := by
  have : IsSepClosed Ksep := IsSepClosure.sep_closed K
  have hn' : (n : Ksep) ≠ 0 := by
    rw [← map_natCast (algebraMap K Ksep)]
    exact (map_ne_zero _).2 hn
  have : NeZero (n : Ksep) := ⟨hn'⟩
  have : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  have hcard : Nat.card (rootsOfUnity n Ksep) = Nat.card (Multiplicative (ZMod n)) := by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  exact ⟨MulEquiv.toAdditive (mulEquivOfCyclicCardEq hcard)⟩

abbrev kummerSeqOpen (n : ℕ) (W : Subgroup Gal(Ksep/K)) : ShortComplex (Rep (ULift.{0} ℤ) W) where
  X₁ := Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n)
  X₂ := Rep.res W.subtype (galUnits.{0} K Ksep)
  X₃ := Rep.res W.subtype (galUnits.{0} K Ksep)
  f := (Rep.resFunctor W.subtype).map (kummerSequence K Ksep n).f
  g := (Rep.resFunctor W.subtype).map (kummerSequence K Ksep n).g
  zero := ((kummerSequence K Ksep n).map (Rep.resFunctor W.subtype)).zero

instance isDiscreteRep_res_galRootsOfUnity_subgroup (n : ℕ) (W : Subgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n)) :=
  isDiscreteRep_res_subtype _ _

instance isDiscreteRep_res_galUnits_subgroup (W : Subgroup Gal(Ksep/K)) :
    IsDiscreteRep (Rep.res W.subtype (galUnits.{0} K Ksep)) :=
  isDiscreteRep_res_subtype _ _

theorem kummerSeqOpen_shortExact {n : ℕ} (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K)) :
    (kummerSeqOpen (K := K) (Ksep := Ksep) n W).ShortExact :=
  shortExact_map_res W (kummerSequence_shortExact n hn)

omit [IsSepClosure K Ksep] in

theorem kummerSeqOpen_g_hom_apply (n : ℕ) (W : Subgroup Gal(Ksep/K))
    (x : Rep.res W.subtype (galUnits.{0} K Ksep)) :
    (kummerSeqOpen (K := K) (Ksep := Ksep) n W).g.hom x = n • x :=
  nsmul_id_hom_apply (galUnits.{0} K Ksep) n x

end Kummer
section Local

variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}


theorem subsingleton_cohomology_one_kummerSeqOpen_X₂ (U : OpenSubgroup Gal(Ksep/K)) :
    Subsingleton (cohomology (kummerSeqOpen (K := K) (Ksep := Ksep) n (U : Subgroup Gal(Ksep/K))).X₂ 1) :=
  (ModuleCat.isZero_iff_subsingleton).1 (isZero_H1_open U)

variable {K Ksep}

theorem injective_cohomologyMap_kummerSeqOpen_f_two (hn : (n : K) ≠ 0)
    (U : OpenSubgroup Gal(Ksep/K)) :
    Function.Injective
      (cohomologyMap (kummerSeqOpen (K := K) (Ksep := Ksep) n (U : Subgroup Gal(Ksep/K))).f 2).hom :=
  cohomologyMap_f_injective_of_subsingleton (kummerSeqOpen_shortExact hn _) 1
    (subsingleton_cohomology_one_kummerSeqOpen_X₂ K Ksep (n := n) U)

end Local
end
end GroundTheory.ProfCoh.KummerCupSupport

open GroundTheory.ProfCoh.KummerCupSupport

attribute [local simp] GroundTheory.Brauer.BrauerGroup.baseChange_mk
attribute [local simp] GroundTheory.Brauer.CrossedProduct.basis_apply
attribute [local simp] GroundTheory.Brauer.CrossedProduct.toMatrix_incl
attribute [local simp] GroundTheory.Brauer.CrossedProduct.toMatrix_u
attribute [local simp] GroundTheory.Brauer.H2mul.coe_relBrauerEquiv
attribute [local simp] GroundTheory.Brauer.H2mul.coe_toRelBrauer
attribute [local simp] GroundTheory.Brauer.H2mul.mulEquivH2_mk
attribute [local simp] GroundTheory.Brauer.H2mul.toBrauerHom_apply
attribute [local simp] GroundTheory.Brauer.H2mul.toBrauer_mk
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.baseChangeTensor_tmul
attribute [local simp] GroundTheory.Brauer.degree_baseChangeCSA
attribute [local simp] GroundTheory.Brauer.degree_matrixCSA
attribute [local simp] GroundTheory.Brauer.degree_tensorCSA
attribute [local simp] GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_coe_invariantsToQuotient
attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galTowerKerEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsInvariant
attribute [local simp] GroundTheory.ProfCoh.coe_unitsOfLE_hom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.evalCharacterEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsTowerHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
section Pairings
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
theorem nsmul_res_galRootsOfUnity_eq_zero (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (d : Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n)) : n • d = 0 :=
  nsmul_eq_zero_of_nonempty_addEquiv (nonempty_addEquiv_galRootsOfUnity (Ksep := Ksep) hn) d
end Pairings
section Key
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
theorem ne_zero_of_natCast_ne_zero' (hn : (n : K) ≠ 0) : n ≠ 0 := by
  rintro rfl
  exact hn Nat.cast_zero
end Key
section Units
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
def unitsInvariantOpen (W : Subgroup Gal(Ksep/K)) (a : (fixedField W)ˣ) :
    (Rep.res W.subtype (galUnits.{0} K Ksep)).ρ.invariants :=
  ⟨Additive.ofMul (Units.map (algebraMap (fixedField W) Ksep : fixedField W →* Ksep) a),
    (Representation.mem_invariants _ _).2 fun σ =>
      congrArg Additive.ofMul (Units.ext ((mem_fixedField_iff _ _).1 (a : fixedField W).2 σ σ.2))⟩
end Units
section Transport
end Transport
section Local
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
variable (n) in

def openChar (U : OpenSubgroup Gal(Ksep/K)) (z : cocycles (zmodRep.{0} (U : Subgroup Gal(Ksep/K)) n) 1) :
    Additive Gal(Ksep/fixedField (U : Subgroup Gal(Ksep/K))) →ₜ+ QZ where
  toFun σ := zmodToQZ n (zmodCocycleHom z (galFixedFieldEquivOpen U (Additive.toMul σ)))
  map_zero' := by
    have h0 : zmodCocycleHom z 1 = 0 := by
      have h := zmodCocycleHom_mul z 1 1
      rw [mul_one] at h
      simpa using h
    simp only [toMul_zero, map_one, h0, map_zero]
  map_add' σ τ := by
    simp only [toMul_add, map_mul, zmodCocycleHom_mul, map_add]
  continuous_toFun :=
    (((isLocallyConstant_zmodCocycleHom z).comp_continuous
      ((continuous_galFixedFieldEquivOpen U).comp continuous_toMul)).comp (zmodToQZ n)).continuous
end Local
end GroundTheory.ProfCoh


