-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_zero_of_divFunEval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:11.463055+00:00
-- url     : https://prove2.me/submissions/649922b7-983a-4a77-81c9-e96e10828d43

import Mathlib
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_c7.hex_2e.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule
import Theorems.hex_1a.hex_27.Thm_GroundTheory_ProfCoh_divFunSequence_shortExact
import Theorems.hex_da.hex_38.Thm_GroundTheory_ProfCoh_isZero_cohomology_of_bijective_nsmul_ulift
import Theorems.hex_c1.hex_38.Thm_GroundTheory_ProfCoh_bijective_nsmul_divFun_rat
import Theorems.hex_a2.hex_e5.Thm_GroundTheory_ProfCoh_bijective_nsmul_rat
import Theorems.hex_49.hex_2d.Thm_GroundTheory_ProfCoh_trivSequence_shortExact
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {I : Type} {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, CompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
  (φ : ∀ i, H i →* G) (hφ : ∀ i, Continuous (φ i))
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : cohomology (divFunRep φ ℤ) 2)
    (hx : ∀ i, (cohomologyMapAlong (φ i) (hφ i) (divFunEval φ ℤ i) 2).hom x = 0) : x = 0 := by
  have hS := divFunSequence_shortExact φ
  have h2 : IsZero (cohomology (divFunSequence φ).X₂ 2) :=
    isZero_cohomology_of_bijective_nsmul_ulift (divFunSequence φ).X₂
      (fun n hn => bijective_nsmul_divFun_rat φ hn) (by norm_num)
  obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS 1 2 rfl) x
    ((ModuleCat.subsingleton_of_isZero h2).elim _ _)
  suffices hy : y = 0 by
    change (δ hS 1 2 rfl).hom y = 0
    rw [hy, map_zero]
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 1 y
  set c : (Fin 1 → G) → divFun φ QZ := cocycleFun (divFunSequence φ).X₃ z with hc

  have hloc : ∀ (i : I) (h : H i), ((c fun _ => φ i h : divFun φ QZ) : I → G → QZ) i 1 = 0 := by
    intro i h
    have hT := trivSequence_shortExact (H i)
    have e := congrArg (fun ψ => ψ.hom ((cohomologyπ _ 1) z))
      (δ_comp_cohomologyMapAlong (φ i) (hφ i) (divFunEvalSequence φ i) hS hT 1 2 rfl)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at e
    have hzero := e.symm.trans (hx i)
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₃ hT 1 2 rfl) _ hzero
    have hw0 : w = 0 := (ModuleCat.subsingleton_of_isZero
      (isZero_cohomology_of_bijective_nsmul_ulift (trivSequence (H i)).X₂
        (fun n hn => bijective_nsmul_rat hn) le_rfl)).elim _ _
    rw [hw0, map_zero] at hw
    have hyi : (cohomologyπ _ 1).hom (cocyclesMapAlong (φ i) (hφ i) (divFunEvalSequence φ i).τ₃ 1 z) =
        0 := by
      rw [show (cohomologyπ _ 1).hom (cocyclesMapAlong (φ i) (hφ i) (divFunEvalSequence φ i).τ₃ 1 z) =
        (cohomologyMapAlong (φ i) (hφ i) (divFunEvalSequence φ i).τ₃ 1).hom ((cohomologyπ _ 1).hom z)
        from (cohomologyMapAlong_cohomologyπ (φ i) (hφ i) (divFunEvalSequence φ i).τ₃ z).symm]
      exact hw.symm
    have hev := congrArg (H1Eval (trivSequence (H i)).X₃ h).hom hyi
    rw [map_zero, H1Eval_cohomology_class_apply, Submodule.Quotient.mk_eq_zero] at hev
    obtain ⟨a, ha⟩ := hev
    have h0 : ((trivSequence (H i)).X₃.ρ h - 1) a = 0 := by
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      rfl
    rw [h0] at ha
    have key : cocycleFun (trivSequence (H i)).X₃
        (cocyclesMapAlong (φ i) (hφ i) (divFunEvalSequence φ i).τ₃ 1 z) =
        fun g => (divFunEval φ QZ i).hom (c (⇑(φ i) ∘ g)) :=
      cochainOf_cocycleι_cocyclesMapAlong (φ i) (hφ i) (divFunEvalSequence φ i).τ₃ z
    have := congrFun key fun _ => h
    rw [← ha] at this
    exact this.symm

  have hd := d_cocycleFun (divFunSequence φ).X₃ z
  have hmul : ∀ g h : G, c (fun _ => g * h) =
      divFunAction φ QZ g (c fun _ => h) + c fun _ => g :=
    fun g h => cocycle_mul_of_d_eq_zero hd g h
  have hlcc : IsLocallyConstant c := isLocallyConstant_cocycleFun _ z
  have hfin : (Set.range c).Finite := hlcc.range_finite
  have hlcx : IsLocallyConstant fun x : G => c fun _ => x :=
    hlcc.comp_continuous (continuous_pi fun _ => continuous_id)
  let b : divFun φ QZ := ⟨fun i x => ((c fun _ => x : divFun φ QZ) : I → G → QZ) i 1, by
    refine ⟨(hfin.biUnion fun f _ => f.2.1).subset fun i hi => ?_, fun i =>
      ⟨hlcx.comp fun f : divFun φ QZ => (f : I → G → QZ) i 1, fun h x => ?_⟩⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 hi
      refine Set.mem_iUnion₂.2 ⟨c fun _ => x, ⟨_, rfl⟩, fun hc => hx ?_⟩
      show ((c fun _ => x : divFun φ QZ) : I → G → QZ) i 1 = 0
      rw [hc]
      rfl
    · show ((c fun _ => φ i h * x : divFun φ QZ) : I → G → QZ) i 1 =
        ((c fun _ => x : divFun φ QZ) : I → G → QZ) i 1
      rw [hmul]
      show ((c fun _ => x : divFun φ QZ) : I → G → QZ) i (1 * φ i h) +
        ((c fun _ => φ i h : divFun φ QZ) : I → G → QZ) i 1 = _
      rw [hloc, add_zero, one_mul, ← mul_one (φ i h), ((c fun _ => x).2.2 i).2]⟩
  let b0 : (cochainsComplex (divFunSequence φ).X₃).X 0 :=
    (⟨fun _ => b, IsLocallyConstant.const _⟩ : locallyConstantCochains (divFunSequence φ).X₃ 0)
  have hz : z = ((cochainsComplex _).toCycles 0 1).hom b0 := by
    apply cocycleFun_injective
    rw [cocycleFun_toCycles]
    funext g
    rw [inhomogeneousD_zero_apply]
    have hg : g = fun _ => g 0 := funext fun j => by rw [Subsingleton.elim j 0]
    apply Subtype.ext
    funext i x
    change ((c g : divFun φ QZ) : I → G → QZ) i x = b.1 i (x * g 0) - b.1 i x
    show _ = ((c fun _ => x * g 0 : divFun φ QZ) : I → G → QZ) i 1 -
      ((c fun _ => x : divFun φ QZ) : I → G → QZ) i 1
    rw [hmul]
    show _ = ((c fun _ => g 0 : divFun φ QZ) : I → G → QZ) i (1 * x) +
      ((c fun _ => x : divFun φ QZ) : I → G → QZ) i 1 - ((c fun _ => x : divFun φ QZ) : I → G → QZ) i 1
    rw [add_sub_cancel_right, one_mul, ← hg]
  rw [hz]
  exact cohomologyπ_toCycles _ 0 1 b0
end GroundTheory.ProfCoh
