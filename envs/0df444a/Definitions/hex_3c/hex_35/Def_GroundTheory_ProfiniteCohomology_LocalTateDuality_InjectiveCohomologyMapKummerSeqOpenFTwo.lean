-- Prove2me | Definitions.hex_3c.hex_35.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
-- name    : GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:35:07.42814+00:00
-- url     : https://prove2.me/theorems/3c356919-ba7c-5793-bd4d-167607954cb4
-- title:
--   Injective Cohomology Map Kummer Seq Open FTwo
-- statement:
--   Definitions and structural lemmas for Injective Cohomology Map Kummer Seq Open FTwo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/InjectiveCohomologyMapKummerSeqOpenFTwo.lean

import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_b5.hex_39.Thm_GroundTheory_ProfCoh_coindShortComplex_shortExact
import Theorems.hex_a1.hex_1d.Thm_GroundTheory_ProfCoh_isZero_cohomology_discreteCoind
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879
import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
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
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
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
import Theorems.hex_82.hex_33.Thm_GroundTheory_ProfCoh_brauerInvEquiv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_72.hex_78.Thm_GroundTheory_ProfCoh_coe_galTowerKerEquiv_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_a7.hex_27.Thm_GroundTheory_ProfCoh_coe_unitsOfLE_hom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_19.hex_ca.Thm_GroundTheory_ProfCoh_evalCharacterEquiv_apply
import Theorems.hex_e3.hex_36.Thm_GroundTheory_ProfCoh_galUnitsResScalars_hom_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_30.hex_1e.Thm_GroundTheory_ProfCoh_unitsResHom_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_67.hex_3b.Thm_GroundTheory_ProfCoh_unitsTowerHom_hom_apply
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
section
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh.InjectiveKummerSupport
open CategoryTheory Limits Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
section Exact
variable (U : Subgroup G)
noncomputable abbrev coindShortComplexOf (X : ShortComplex (Rep.{u} k U)) : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (Rep.coindMap U.subtype X.f) (Rep.coindMap U.subtype X.g) (by
    ext F x
    exact congrArg (fun φ => φ.hom (F.1 x)) X.zero)
theorem shortExact_coindShortComplexOf {X : ShortComplex (Rep.{u} k U)} (hX : X.ShortExact) :
    (coindShortComplexOf U X).ShortExact := by
  have hf : Function.Injective X.f.hom := (Rep.mono_iff_injective _).1 hX.mono_f
  have hexact := hX.exact.map (forget₂ (Rep.{u} k U) (ModuleCat.{u} k))
  rw [ShortComplex.moduleCat_exact_iff] at hexact
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)),
      ShortComplex.moduleCat_exact_iff]
    intro F₀ hF₀
    let F : Rep.coind U.subtype X.X₂ := F₀
    have hF : ∀ x, X.g.hom (F.1 x) = 0 := fun x =>
      congrArg (fun φ : Rep.coind U.subtype X.X₃ => φ.1 x) hF₀
    have hy : ∀ x, ∃ y, X.f.hom y = F.1 x := fun x => hexact (F.1 x) (hF x)
    choose y hy using hy
    refine ⟨(⟨y, fun u x => hf ?_⟩ : Rep.coind U.subtype X.X₁), Subtype.ext (funext hy)⟩
    rw [hy, F.2 u x, ← hy x]
    exact (Rep.hom_comm_apply X.f u (y x)).symm
  · refine (Rep.mono_iff_injective _).2 fun a b h => Subtype.ext (funext fun x => hf ?_)
    exact congrArg (fun φ : Rep.coind U.subtype X.X₂ => φ.1 x) h
  · have := hX.epi_g
    exact (Rep.coindFunctor k U.subtype).map_epi X.g
noncomputable def coindEvalOneShortComplex (X : ShortComplex (Rep.{u} k U)) :
    (coindShortComplexOf U X).map (Rep.resFunctor U.subtype) ⟶ X where
  τ₁ := coindEvalOne U X.X₁
  τ₂ := coindEvalOne U X.X₂
  τ₃ := coindEvalOne U X.X₃
  comm₁₂ := by
    ext f
    rfl
  comm₂₃ := by
    ext f
    rfl
end Exact
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G)
section Naturality
@[reassoc]
theorem shapiroMap_naturality {B B' : Rep.{u} k (U : Subgroup G)} [IsDiscreteRep B]
    [IsDiscreteRep B'] (g : B ⟶ B') (n : ℕ) :
    cohomologyMap (Rep.coindMap (U : Subgroup G).subtype g) n ≫ shapiroMap U B' n =
      shapiroMap U B n ≫ cohomologyMap g n := by
  rw [← cohomologyMapAlong_id_eq_cohomologyMap, ← cohomologyMapAlong_id_eq_cohomologyMap,
    shapiroMap, shapiroMap, ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
  rfl
end Naturality
instance isDiscreteRep_coind_res (A : Rep.{u} k G) [IsDiscreteRep A] :
    IsDiscreteRep (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)) :=
  isDiscreteRep_coind U _
section Acyclic
variable (X : Type u) [AddCommGroup X] [Module k X]
instance isDiscreteRep_coind_discreteCoind :
    IsDiscreteRep (Rep.coind (U : Subgroup G).subtype (discreteCoind k (U : Subgroup G) X)) :=
  isDiscreteRep_coind U _
noncomputable def coindDiscreteCoindIso :
    Rep.coind (U : Subgroup G).subtype (discreteCoind k (U : Subgroup G) X) ≅
      discreteCoind k G X where
  hom := Rep.ofHom ⟨
    { toFun := fun F => ⟨fun x => (F.1 x) 1,
        (isLocallyConstant_coind U (discreteCoind k (U : Subgroup G) X) F).comp
          fun ψ : LocallyConstant (U : Subgroup G) X => ψ 1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, fun g => by
        ext F x
        rfl⟩
  inv := Rep.ofHom ⟨
    { toFun := fun φ => ⟨fun x => ⟨fun v => φ ((v : G) * x),
          φ.isLocallyConstant.comp_continuous (continuous_subtype_val.mul continuous_const)⟩,
        fun u x => by
          ext v
          simp [mul_assoc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, fun g => by
        ext φ x v
        change φ ((v : G) * x * g) = φ ((v : G) * (x * g))
        rw [mul_assoc]⟩
  hom_inv_id := by
    ext F x v
    change (F.1 ((v : G) * x)) 1 = F.1 x v
    rw [show (v : G) * x = (U : Subgroup G).subtype v * x from rfl, F.2 v x]
    simp
  inv_hom_id := by
    ext φ x
    change φ (((1 : (U : Subgroup G)) : G) * x) = φ x
    simp
theorem isZero_cohomology_coind_discreteCoind (n : ℕ) :
    IsZero (cohomology (Rep.coind.{u} (U : Subgroup G).subtype
      (discreteCoind k (U : Subgroup G) X)) (n + 1)) :=
  (isZero_cohomology_discreteCoind k G X n).of_iso
    (cohomologyIsoOfIso (coindDiscreteCoindIso U X) (n + 1))
end Acyclic
section DegreeZero
variable (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B]
omit [IsTopologicalGroup G] [CompactSpace G] [IsDiscreteRep B] in

theorem coind_invariant_apply (f : (Rep.coind (U : Subgroup G).subtype B).ρ.invariants) (x : G) :
    f.1.1 x = f.1.1 1 := by
  have h : f.1.1 (1 * x) = f.1.1 1 :=
    congrArg (fun φ : Rep.coind (U : Subgroup G).subtype B => φ.1 1) (f.2 x)
  rwa [one_mul] at h
noncomputable def coindInvariantsEval :
    (Rep.coind (U : Subgroup G).subtype B).ρ.invariants →ₗ[k] B.ρ.invariants where
  toFun f := ⟨f.1.1 1, fun u => by
    have h := f.1.2 u 1
    simp only [Subgroup.subtype_apply, mul_one] at h
    rw [← h, coind_invariant_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [IsTopologicalGroup G] [CompactSpace G] [IsDiscreteRep B] in
theorem coindInvariantsEval_bijective : Function.Bijective (coindInvariantsEval U B) := by
  refine ⟨fun f f' h => ?_, fun b => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [coind_invariant_apply, coind_invariant_apply U B f']
    exact congrArg Subtype.val h
  · refine ⟨⟨⟨fun _ => b.1, fun u _ => (b.2 u).symm⟩, fun g => rfl⟩, rfl⟩
theorem cocyclesIso₀_hom_comp_f {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : Rep.{u} k Γ) [IsDiscreteRep A] :
    (cocyclesIso₀ A).hom ≫ ModuleCat.ofHom (invariantsToCochains₀ A) =
      (cochainsComplex A).iCycles 0 := by
  dsimp only [cocyclesIso₀, KernelFork.mapIsoOfIsLimit]
  exact (KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)
theorem isIso_shapiroMap_zero : IsIso (shapiroMap U B 0) := by
  set ψ := cochainsMapAlong (A := Rep.coind (U : Subgroup G).subtype B) (B := B)
    (U : Subgroup G).subtype (continuous_subgroup_subtype _) (coindEvalOne (U : Subgroup G) B)
  have hψ : HomologicalComplex.cyclesMap ψ 0 = (cocyclesIso₀ _).hom ≫
      ModuleCat.ofHom (coindInvariantsEval U B) ≫ (cocyclesIso₀ B).inv := by
    have hK := cocyclesIso₀_hom_comp_f (Rep.coind (U : Subgroup G).subtype B)
    have hL := cocyclesIso₀_hom_comp_f B
    have hinj : Function.Injective ((cochainsComplex B).iCycles 0).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    refine ModuleCat.hom_ext (LinearMap.ext fun z => hinj ?_)
    have e1 := congrArg (fun f => f.hom z) (HomologicalComplex.cyclesMap_i ψ 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
    rw [e1, ← hL, ← hK]
    set w := (cocyclesIso₀ (Rep.coind (U : Subgroup G).subtype B)).hom.hom z
    have e2 : (cocyclesIso₀ B).hom.hom ((cocyclesIso₀ B).inv.hom (coindInvariantsEval U B w)) =
        coindInvariantsEval U B w := by
      simp
    change (ψ.f 0).hom (invariantsToCochains₀ _ w) =
      invariantsToCochains₀ B ((cocyclesIso₀ B).hom.hom
        ((cocyclesIso₀ B).inv.hom (coindInvariantsEval U B w)))
    rw [e2]
    apply Subtype.ext
    funext x
    rfl
  haveI : IsIso (ModuleCat.ofHom (coindInvariantsEval U B)) :=
    (LinearEquiv.ofBijective _ (coindInvariantsEval_bijective U B)).toModuleIso.isIso_hom
  haveI : IsIso (HomologicalComplex.cyclesMap ψ 0) := by
    rw [hψ]
    infer_instance
  have h := CochainComplex.isoHomologyπ₀_inv_naturality ψ
  have h' : HomologicalComplex.homologyMap ψ 0 = (cochainsComplex _).isoHomologyπ₀.inv ≫
      HomologicalComplex.cyclesMap ψ 0 ≫ (cochainsComplex B).isoHomologyπ₀.hom := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change IsIso (HomologicalComplex.homologyMap ψ 0)
  rw [h']
  infer_instance
end DegreeZero
section Shapiro
theorem isIso_shapiroMap (n : ℕ) :
    ∀ (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B], IsIso (shapiroMap U B n) := by
  induction n with
  | zero => intro B _; exact isIso_shapiroMap_zero U B
  | succ n ih =>
    intro B _
    let X := coindShortComplex B
    have hX : X.ShortExact := coindShortComplex_shortExact B
    have hY : (coindShortComplexOf (U : Subgroup G) X).ShortExact :=
      shortExact_coindShortComplexOf _ hX
    have i1 : IsDiscreteRep X.X₁ := isDiscreteRep_coindShortComplex_X₁ B
    have i2 : IsDiscreteRep X.X₂ := isDiscreteRep_coindShortComplex_X₂ B
    have i3 : IsDiscreteRep X.X₃ := isDiscreteRep_coindShortComplex_X₃ B
    have j1 : IsDiscreteRep (coindShortComplexOf (U : Subgroup G) X).X₁ := isDiscreteRep_coind U X.X₁
    have j2 : IsDiscreteRep (coindShortComplexOf (U : Subgroup G) X).X₂ := isDiscreteRep_coind U X.X₂
    have j3 : IsDiscreteRep (coindShortComplexOf (U : Subgroup G) X).X₃ := isDiscreteRep_coind U X.X₃
    have hcomm : δ hY n (n + 1) rfl ≫ shapiroMap U X.X₁ (n + 1) =
        shapiroMap U X.X₃ n ≫ δ hX n (n + 1) rfl :=
      δ_comp_cohomologyMapAlong (U : Subgroup G).subtype (continuous_subgroup_subtype _)
        (coindEvalOneShortComplex (U : Subgroup G) X) hY hX n (n + 1) rfl

    have hδU : Epi (δ hX n (n + 1) rfl) :=
      (cohomology_exact₁ hX n (n + 1) rfl).epi_f
        ((isZero_cohomology_discreteCoind k (U : Subgroup G) B n).eq_of_tgt _ _)
    have hδG : Epi (δ hY n (n + 1) rfl) :=
      (cohomology_exact₁ hY n (n + 1) rfl).epi_f
        ((isZero_cohomology_coind_discreteCoind U B n).eq_of_tgt _ _)
    have e3 : IsIso (shapiroMap U X.X₃ n) := ih X.X₃
    have e2 : IsIso (shapiroMap U X.X₂ n) := ih X.X₂
    have hepi : Epi (shapiroMap U X.X₁ (n + 1)) := by
      have : Epi (δ hY n (n + 1) rfl ≫ shapiroMap U X.X₁ (n + 1)) := by
        rw [hcomm]
        exact @epi_comp _ _ _ _ _ (shapiroMap U X.X₃ n) (@IsIso.epi_of_iso _ _ _ _ _ e3)
          (δ hX n (n + 1) rfl) hδU
      exact epi_of_epi (δ hY n (n + 1) rfl) _
    have hmono : Mono (shapiroMap U X.X₁ (n + 1)) := by
      rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hδG x
      have h1 : (δ hX n (n + 1) rfl).hom ((shapiroMap U X.X₃ n).hom y) = 0 := by
        have := congrArg (fun f => f.hom y) hcomm
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
        rw [← this, hx]
      obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
        (cohomology_exact₃ hX n (n + 1) rfl) _ h1
      obtain ⟨z', rfl⟩ := (ModuleCat.epi_iff_surjective _).1
        (@IsIso.epi_of_iso _ _ _ _ (shapiroMap U X.X₂ n) e2) z
      have h2 : (shapiroMap U X.X₃ n).hom
          ((cohomologyMap (coindShortComplexOf (U : Subgroup G) X).g n).hom z') =
          (shapiroMap U X.X₃ n).hom y := by
        have := congrArg (fun f => f.hom z') (shapiroMap_naturality U X.g n)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
        exact this.trans hz
      have hinj := (ModuleCat.mono_iff_injective _).1
        (@IsIso.mono_of_iso _ _ _ _ (shapiroMap U X.X₃ n) e3)
      rw [← hinj h2]
      have := congrArg (fun f => f.hom z') (comp_δ hY n (n + 1) rfl)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at this
      exact this
    show IsIso (shapiroMap U X.X₁ (n + 1))
    exact @isIso_of_mono_of_epi _ _ _ _ _ _ hmono hepi
instance isIso_shapiroMap' (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B] (n : ℕ) :
    IsIso (shapiroMap U B n) :=
  isIso_shapiroMap U n B
noncomputable def shapiroIso (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B] (n : ℕ) :
    cohomology (Rep.coind (U : Subgroup G).subtype B) n ≅ cohomology B n :=
  asIso (shapiroMap U B n)
end Shapiro
section Corestriction
variable (A : Rep.{u} k G) [IsDiscreteRep A]
noncomputable def _root_.GroundTheory.ProfCoh.cohomologyCores (n : ℕ) :
    cohomology (Rep.res (U : Subgroup G).subtype A) n ⟶ cohomology A n :=
  inv (shapiroMap U (Rep.res (U : Subgroup G).subtype A) n) ≫
    cohomologyMap (coindTrace (U : Subgroup G) A) n
end Corestriction
end GroundTheory.ProfCoh.InjectiveKummerSupport

end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh.InjectiveKummerSupport
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section SubgroupOf
variable {U V : Subgroup G} (h : V ≤ U) (A : Rep.{u} k G)
def resSubgroupOfInvHom :
    Rep.res (Subgroup.subgroupOfEquivOfLe h).toMonoidHom (Rep.res V.subtype A) ⟶
      Rep.res (V.subgroupOf U).subtype (Rep.res U.subtype A) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
variable [IsDiscreteRep A]
end SubgroupOf
abbrev openSubgroupOf (U V : OpenSubgroup G) : OpenSubgroup (U : Subgroup G) where
  toSubgroup := (V : Subgroup G).subgroupOf U
  isOpen' := V.isOpen.preimage continuous_subtype_val
variable [CompactSpace G] (C : Rep.{u} k G) [IsDiscreteRep C]
noncomputable def _root_.GroundTheory.ProfCoh.cohomologyCoresLE {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomology (Rep.res (V : Subgroup G).subtype C) n ⟶
      cohomology (Rep.res (U : Subgroup G).subtype C) n :=
  cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
      (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ C) n ≫
    cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n
end GroundTheory.ProfCoh.InjectiveKummerSupport

end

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
attribute [local simp] GroundTheory.ProfCoh.brauerInvEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galTowerKerEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsOfLE_hom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.evalCharacterEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.galUnitsResScalars_hom_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsTowerHom_hom_apply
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
open CategoryTheory Limits
universe u
section CoresNaturality
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
end CoresNaturality
section Kummer
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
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
omit [IsSepClosure K Ksep] in
theorem kummerSeqOpen_g (n : ℕ) (W : Subgroup Gal(Ksep/K)) :
    (kummerSeqOpen (K := K) (Ksep := Ksep) n W).g = n • 𝟙 (Rep.res W.subtype (galUnits.{0} K Ksep)) :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x =>
    (kummerSeqOpen_g_hom_apply n W x).trans
      (nsmul_id_hom_apply (Rep.res W.subtype (galUnits.{0} K Ksep)) n x).symm))
theorem cohomologyMap_kummerSeqOpen_g_apply (n : ℕ) (W : Subgroup Gal(Ksep/K)) (i : ℕ)
    (y : cohomology (Rep.res W.subtype (galUnits.{0} K Ksep)) i) :
    (cohomologyMap (kummerSeqOpen (K := K) (Ksep := Ksep) n W).g i).hom y = n • y := by
  rw [kummerSeqOpen_g]
  exact cohomologyMap_nsmul_id_apply _ n i y
end Kummer
section Local
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
attribute [local irreducible] localClassFormationOfIsSepClosure
theorem subsingleton_cohomology_one_kummerSeqOpen_X₂ (U : OpenSubgroup Gal(Ksep/K)) :
    Subsingleton (cohomology (kummerSeqOpen (K := K) (Ksep := Ksep) n (U : Subgroup Gal(Ksep/K))).X₂ 1) :=
  (ModuleCat.isZero_iff_subsingleton).1 ((localClassFormationOfIsSepClosure K Ksep).isZero_H1_open_subgroups U)
variable {K Ksep}
theorem injective_cohomologyMap_kummerSeqOpen_f_two (hn : (n : K) ≠ 0)
    (U : OpenSubgroup Gal(Ksep/K)) :
    Function.Injective
      (cohomologyMap (kummerSeqOpen (K := K) (Ksep := Ksep) n (U : Subgroup Gal(Ksep/K))).f 2).hom :=
  cohomologyMap_f_injective_of_subsingleton (kummerSeqOpen_shortExact hn _) 1
    (subsingleton_cohomology_one_kummerSeqOpen_X₂ K Ksep (n := n) U)
noncomputable def rootsOfUnityInv (n : ℕ) (U : OpenSubgroup Gal(Ksep/K)) :
    cohomology (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n)) 2 →+ QZ :=
  ((localClassFormationOfIsSepClosure K Ksep).inv U).comp
    (cohomologyMap (kummerSeqOpen (K := K) (Ksep := Ksep) n (U : Subgroup Gal(Ksep/K))).f 2).hom.toAddMonoidHom
theorem rootsOfUnityInv_injective (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K)) :
    Function.Injective (rootsOfUnityInv (Ksep := Ksep) n U) :=
  ((localClassFormationOfIsSepClosure K Ksep).inv_bijective U).1.comp
    (injective_cohomologyMap_kummerSeqOpen_f_two hn U)
theorem range_rootsOfUnityInv (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K)) :
    (rootsOfUnityInv (Ksep := Ksep) n U).range = (zmodToQZ n).range := by
  have : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  set F := localClassFormationOfIsSepClosure K Ksep
  set S := kummerSeqOpen (K := K) (Ksep := Ksep) n (U : Subgroup Gal(Ksep/K))
  have hS : S.ShortExact := kummerSeqOpen_shortExact hn _
  ext q
  simp only [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine exists_zmodToQZ_eq ?_
    have h0 : n • (cohomologyMap S.f 2).hom x = 0 := by
      rw [← cohomologyMap_kummerSeqOpen_g_apply n (U : Subgroup Gal(Ksep/K)) 2]
      exact cohomologyMap_g_cohomologyMap_f_apply (S := S) 2 x
    calc n • rootsOfUnityInv n U x = F.inv U (n • (cohomologyMap S.f 2).hom x) :=
          (map_nsmul (F.inv U) n ((cohomologyMap S.f 2).hom x)).symm
      _ = 0 := by rw [h0]; exact (F.inv U).map_zero
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := (F.inv_bijective U).2 (zmodToQZ n a)
    have hny : n • y = 0 := by
      apply (F.inv_bijective U).1
      rw [map_nsmul, hy, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul,
        map_zero, map_zero]
    obtain ⟨x, hx⟩ := exists_cohomologyMap_f_eq hS 2 y
      ((cohomologyMap_kummerSeqOpen_g_apply n _ 2 y).trans hny)
    exact ⟨x, show F.inv U ((cohomologyMap S.f 2).hom x) = _ by rw [hx, hy]⟩
noncomputable def localInvRootsOfUnity (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K)) :
    cohomology (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n)) 2 ≃+
      ZMod n :=
  haveI : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  (AddMonoidHom.ofInjective (rootsOfUnityInv_injective hn U)).trans
    ((AddEquiv.addSubgroupCongr (range_rootsOfUnityInv hn U)).trans
      (AddMonoidHom.ofInjective (zmodToQZ_injective (n := n))).symm)
end Local
end GroundTheory.ProfCoh


