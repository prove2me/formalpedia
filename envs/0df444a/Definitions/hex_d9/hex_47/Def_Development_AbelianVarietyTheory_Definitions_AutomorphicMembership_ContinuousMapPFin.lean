-- Prove2me | Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:18:04.601001+00:00
-- url     : https://prove2.me/theorems/d947d991-c5e0-5550-a59e-321501ae8879
-- title:
--   Continuous Map PFin
-- statement:
--   Definitions and structural lemmas for Continuous Map PFin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_30.hex_60.Thm_Formalism_HN_DualPolygon_dual_dual
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_b7.hex_94.Thm_GlobalTheory_CuspRep_isOpen_stab_of_mem_nhds
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_63.hex_70.Thm_GlobalTheory_DefiniteBC_embU_conjugate
import Theorems.hex_f4.hex_5b.Thm_GlobalTheory_DefiniteBC_hasWeightAt_conjugate
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_DefiniteBC_nodup_infOfWeight
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_UnitaryBC_isAutRepU_const
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_b6.hex_2d.Thm_UpperTheory_Reformulated_B_IsOpenStabilizer_isOpen_stab_of_mem_nhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
namespace GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
@[simp] theorem RU_apply (x g : UA E n) (φ : UA E n → ℂ) : RU E n x φ g = φ (g * x) := rfl
theorem RU_RU (x y : UA E n) (φ : UA E n → ℂ) : RU E n x (RU E n y φ) = RU E n (x * y) φ := by
  rw [map_mul]; rfl
instance : (finU E n).Normal := MonoidHom.normal_ker _
instance : (infU E n).Normal := MonoidHom.normal_ker _
theorem fin_mul_inf {k x : UA E n} (hk : k ∈ finU E n) (hx : x ∈ infU E n) : k * x = x * k := by
  have h1 : GeneralLinearGroup.map (pInf E) k.1 = 1 := hk
  have h2 : GeneralLinearGroup.map (pFin E) x.1 = 1 := hx
  refine Subtype.ext (ga_ext ?_ ?_)
  · simp only [Subgroup.coe_mul, map_mul, h1, one_mul, mul_one]
  · simp only [Subgroup.coe_mul, map_mul, h2, one_mul, mul_one]
variable (E n) in

def autU : Submodule ℂ (UA E n → ℂ) where
  carrier := {φ | IsAutFormU φ}
  add_mem' {a b} ha hb := by
    refine ⟨ha.cont.add hb.cont, fun γ hγ g => by simp [ha.left γ hγ g, hb.left γ hγ g],
      (smoothPart ((RU E n).comp (finU E n).subtype)).add_mem ha.level hb.level, ?_⟩
    have := ha.kfin
    have := hb.kfin
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k : infU E n => RU E n k a) ⊔
      Submodule.span ℂ (Set.range fun k : infU E n => RU E n k b)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  zero_mem' := by
    refine ⟨continuous_const, fun _ _ _ => rfl, (smoothPart ((RU E n).comp (finU E n).subtype)).zero_mem, ?_⟩
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact map_zero (RU E n k)
  smul_mem' c {a} ha := by
    refine ⟨ha.cont.const_smul c, fun γ hγ g => by simp [ha.left γ hγ g],
      (smoothPart ((RU E n).comp (finU E n).subtype)).smul_mem c ha.level, ?_⟩
    have := ha.kfin
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun k : infU E n => RU E n k a))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
theorem smooth_normal {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subgroup G) [hN : N.Normal] (x : G) {v : V} (h : IsOpen {k : N | ρ k v = v}) :
    IsOpen {k : N | ρ k (ρ x v) = ρ x v} := by
  let c : N → N := fun k => ⟨x⁻¹ * k * x, hN.conj_mem' _ k.2 x⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  convert h.preimage hc using 1
  ext k
  change ρ k (ρ x v) = ρ x v ↔ ρ (x⁻¹ * k * x) v = v
  have hm : ∀ a b u, ρ a (ρ b u) = ρ (a * b) u := fun a b u => by rw [map_mul]; rfl
  constructor
  · intro e
    rw [mul_assoc, ← hm, ← hm, e, hm, inv_mul_cancel, map_one, Module.End.one_apply]
  · intro e
    conv_rhs => rw [← e]
    rw [hm, hm, mul_assoc, mul_inv_cancel_left]
theorem RU_mem_autU (x : UA E n) (φ : UA E n → ℂ) (h : φ ∈ autU E n) : RU E n x φ ∈ autU E n := by
  refine ⟨h.cont.comp (continuous_mul_const x), fun γ hγ g => ?_, ?_, ?_⟩
  · rw [RU_apply, RU_apply, mul_assoc, h.left γ hγ]
  · exact smooth_normal (RU E n) (finU E n) x h.level
  · have := h.kfin
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k : infU E n => RU E n k φ)).map
      (RU E n x)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨⟨x⁻¹ * k * x, Subgroup.Normal.conj_mem' inferInstance _ k.2 x⟩, rfl⟩, ?_⟩
    simp only [RU_RU, mul_assoc, mul_inv_cancel_left]
variable (E n) in

def autRep : Representation ℂ (UA E n) (autU E n) := sub (RU E n) (autU E n) RU_mem_autU
variable (E n) in

abbrev Wt : Type := InfinitePlace E → DomWeight n
def zeroWt (n : ℕ) : DomWeight n := ⟨0, antitone_const⟩
theorem dual_dual (lam : DomWeight n) : lam.dual.dual = lam := by
  cases lam
  simp [DomWeight.dual]
open Classical in

def Wt.at (W : Wt E n) (τ : E →+* ℂ) : DomWeight n :=
  if (InfinitePlace.mk τ).embedding = τ then W (InfinitePlace.mk τ) else (W (InfinitePlace.mk τ)).dual
omit [NumberField E] [IsCMField E] in

@[simp] theorem Wt.at_embedding (W : Wt E n) (v : InfinitePlace E) : W.at v.embedding = W v := by
  simp [Wt.at]
theorem conjugate_ne (τ : E →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := fun h =>
  InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk τ))
    (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 h))
def Wt.ofFam (lam : (E →+* ℂ) → DomWeight n) : Wt E n := fun v => lam v.embedding
theorem Wt.at_ofFam {lam : (E →+* ℂ) → DomWeight n} (h : ∀ τ, lam (ComplexEmbedding.conjugate τ) = (lam τ).dual)
    (τ : E →+* ℂ) : (Wt.ofFam lam).at τ = lam τ := by
  unfold Wt.at Wt.ofFam
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · rw [if_pos e, e]
  · rw [if_neg (by rw [e]; exact conjugate_ne τ), e, h, dual_dual]
def infW (W : Wt E n) (τ : E →+* ℂ) : Multiset ℂ := infOfWeight (W.at τ)
omit [NumberField E] [IsCMField E] in

theorem infW_card (W : Wt E n) (τ : E →+* ℂ) : Multiset.card (infW W τ) = n := by
  simp [infW, infOfWeight]
omit [NumberField E] [IsCMField E] in

theorem infW_alg (W : Wt E n) (τ : E →+* ℂ) :
    (infW W τ).Nodup ∧ ∀ x ∈ infW W τ, ∃ k : ℤ, x = (k : ℂ) + ((n : ℂ) - 1) / 2 := by
  refine ⟨GlobalTheory.DefiniteBC.nodup_infOfWeight _, fun x hx => ?_⟩
  rw [infW, infOfWeight, Multiset.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact ⟨(W.at τ).w k - (k : ℕ), by push_cast; ring⟩
def cAll : UA E n →* (InfinitePlace E → GL (Fin n) ℂ) := MonoidHom.pi fun v => cEmb v.embedding
abbrev Wt.Sp (W : Wt E n) : Type := Formalism.L2.DIV.VV ℂ (ι := InfinitePlace E) W
def Wt.rep (W : Wt E n) : Representation ℂ (infU E n) W.Sp :=
  (Formalism.L2.DIV.rhoK (K := ℂ) (ι := InfinitePlace E) W).comp (cAll.comp (infU E n).subtype)
instance (W : Wt E n) : FiniteDimensional ℂ W.Sp :=
  haveI : ∀ v, Finite (Formalism.GradedWeylDivisibility.ssIdx n n (W v).natW) := fun _ => (Formalism.GradedWeylDivisibility.sSIdxFinite n n _).to_subtype
  Module.Finite.of_basis (Formalism.L2.DIV.bVV ℂ W)
def algForms (W : Wt E n) : Submodule ℂ (W.Sp →ₗ[ℂ] (UA E n → ℂ)) where
  carrier := {f | (∀ v, f v ∈ autU E n) ∧ ∀ (x : infU E n) v, f (W.rep x v) = RU E n x (f v)}
  add_mem' ha hb := ⟨fun v => add_mem (ha.1 v) (hb.1 v), fun x v => by
    rw [LinearMap.add_apply, LinearMap.add_apply, ha.2, hb.2, map_add]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => rfl⟩
  smul_mem' c _ ha := ⟨fun v => Submodule.smul_mem _ c (ha.1 v), fun x v => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ha.2, map_smul]⟩
def postRep (W : Wt E n) : Representation ℂ (finU E n) (W.Sp →ₗ[ℂ] (UA E n → ℂ)) where
  toFun k := LinearMap.llcomp ℂ _ _ _ (RU E n k)
  map_one' := LinearMap.ext fun f => LinearMap.ext fun v => funext fun g => congrArg (f v) (mul_one g)
  map_mul' a b := LinearMap.ext fun f => LinearMap.ext fun v => funext fun g => congrArg (f v) (mul_assoc g a b).symm
@[simp] theorem postRep_apply (W : Wt E n) (k : finU E n) (f : W.Sp →ₗ[ℂ] (UA E n → ℂ)) (v : W.Sp) :
    postRep W k f v = RU E n k (f v) := rfl
theorem postRep_mem (W : Wt E n) (k : finU E n) (f : W.Sp →ₗ[ℂ] (UA E n → ℂ)) (h : f ∈ algForms W) :
    postRep W k f ∈ algForms W :=
  ⟨fun v => RU_mem_autU _ _ (h.1 v), fun x v => by
    rw [postRep_apply, postRep_apply, h.2, RU_RU, RU_RU, fin_mul_inf k.2 x.2]⟩
def algRep (W : Wt E n) : Representation ℂ (finU E n) (algForms W) := sub (postRep W) (algForms W) (postRep_mem W)
def algForms.val {W : Wt E n} (f : algForms W) (g : UA E n) : Module.Dual ℂ W.Sp := (LinearMap.proj g).comp f.1
variable (E n) in

@[ext] structure AutSub where

  V : Submodule ℂ (UA E n → ℂ)
  isAut : IsAutRepU V
namespace AutSub
variable (π π' : AutSub E n)
def rep : Representation ℂ (UA E n) π.V := sub (RU E n) π.V π.isAut.stable
@[simp] theorem rep_val (x : UA E n) (φ : π.V) : (π.rep x φ).1 = RU E n x φ.1 := rfl
theorem le_autU : π.V ≤ autU E n := π.isAut.aut
def Iso : Prop := Nonempty (π.rep.Equiv π'.rep)
variable (E n) in

instance setoid : Setoid (AutSub E n) where
  r := Iso
  iseqv := ⟨fun π => ⟨.refl π.rep⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩
def incl : π.rep.IntertwiningMap (autRep E n) := ⟨Submodule.inclusion π.le_autU, fun _ => rfl⟩
def mult : ℕ := Module.finrank ℂ (π.rep.IntertwiningMap (autRep E n))
def finPart (W : Wt E n) : Submodule ℂ (algForms W) :=
  ⨅ v : W.Sp, π.V.comap ((LinearMap.applyₗ v).comp (algForms W).subtype)
variable {π} in

theorem mem_finPart {W : Wt E n} {f : algForms W} : f ∈ π.finPart W ↔ ∀ v, f.1 v ∈ π.V := Submodule.mem_iInf _
def finRep (W : Wt E n) : Representation ℂ (finU E n) (π.finPart W) :=
  sub (algRep W) (π.finPart W) fun k _ h => mem_finPart.2 fun v => π.isAut.stable k _ (mem_finPart.1 h v)
def IsLocComp (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin n) (w.adicCompletion E))) : Prop :=
  IsCompAlong π.V (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ
def IsSat (w : HeightOneSpectrum (𝓞 E)) (α : Fin (n / 2) → ℂˣ) : Prop :=
  ∃ (s : w.adicCompletion E →+* w.adicCompletion E) (ϖ : w.adicCompletion E) (q : ℕ),
    (∀ x : E, s (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x)) ∧
      IsUnramInv ϖ s q ∧ HasSatAt π.V w s ϖ q α
variable {π π'}
theorem Iso.exists_map (h : Iso π π') : ∃ T : π.V →ₗ[ℂ] (UA E n → ℂ), Function.Injective T ∧ (∀ φ, T φ ∈ π'.V) ∧
    ∀ x φ, T (π.rep x φ) = RU E n x (T φ) := by
  obtain ⟨e⟩ := h
  exact ⟨π'.V.subtype ∘ₗ e.toLinearMap, Subtype.val_injective.comp e.toLinearEquiv.injective, fun φ => (e φ).2,
    fun x φ => congrArg Subtype.val (LinearMap.congr_fun (e.isIntertwining' x) φ)⟩
theorem Iso.isCompAlong (h : Iso π π') {Gv : Subgroup (UA E n)} {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W]
    {p : Gv →* H} {σ : Representation ℂ H W} (hσ : IsCompAlong π.V Gv p σ) : IsCompAlong π'.V Gv p σ := by
  obtain ⟨T, hi, hm, hT⟩ := h.exists_map
  obtain ⟨h1, f, h0, hf, h2⟩ := hσ
  refine ⟨h1, T ∘ₗ f.codRestrict _ hf, fun e => h0 (LinearMap.ext fun v => ?_), fun v => hm _, fun x v => ?_⟩
  · exact congrArg Subtype.val (hi ((LinearMap.congr_fun e v).trans (map_zero T).symm))
  · exact (congrArg T (Subtype.ext (h2 x v))).trans (hT x ⟨f v, hf v⟩)
theorem Iso.isUnramU (h : Iso π π') {w : HeightOneSpectrum (𝓞 E)} (hw : IsUnramU π.V w) : IsUnramU π'.V w := by
  obtain ⟨T, hi, hm, hT⟩ := h.exists_map
  obtain ⟨φ, hφ, h0, h1⟩ := hw
  refine ⟨T ⟨φ, hφ⟩, hm _, fun e => h0 (congrArg Subtype.val (hi (e.trans (map_zero T).symm))), fun x hx hk => ?_⟩
  rw [← hT]
  exact congrArg T (Subtype.ext (h1 x hx hk))
theorem Iso.isSat (h : Iso π π') {w : HeightOneSpectrum (𝓞 E)} {α : Fin (n / 2) → ℂˣ} (hα : π.IsSat w α) :
    π'.IsSat w α := by
  obtain ⟨s, ϖ, q, h1, h2, b, hb, h3, p, hp, σ, h4, h5⟩ := hα
  exact ⟨s, ϖ, q, h1, h2, b, hb, h3, p, hp, σ, h.isCompAlong h4, h5⟩
theorem Iso.mult_eq (h : Iso π π') : π.mult = π'.mult := by
  obtain ⟨e⟩ := h
  refine LinearEquiv.finrank_eq
    { toFun := fun f => f.comp e.symm.toIntertwiningMap
      invFun := fun f => f.comp e.toIntertwiningMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => DFunLike.ext _ _ fun v => congrArg f (e.symm_apply_apply v)
      right_inv := fun f => DFunLike.ext _ _ fun v => congrArg f (e.apply_symm_apply v) }
theorem IsLocComp.congr {w : HeightOneSpectrum (𝓞 E)} {σ σ' : SmIrr (GL (Fin n) (w.adicCompletion E))}
    (h : π.IsLocComp w σ) (hπ : Iso π π') (hσ : Nonempty (σ.ρ.Equiv σ'.ρ)) : π'.IsLocComp w σ' := by
  obtain ⟨-, f, h0, hf, h2⟩ := hπ.isCompAlong h
  obtain ⟨e⟩ := hσ
  refine ⟨σ'.irred, f ∘ₗ e.symm.toLinearMap, fun h => h0 (LinearMap.ext fun v => ?_), fun v => hf _, fun x v => ?_⟩
  · exact (congrArg f (e.symm_apply_apply v)).symm.trans (LinearMap.congr_fun h (e v))
  · exact (congrArg f (LinearMap.congr_fun (e.symm.isIntertwining' _) v)).trans (h2 x _)
end AutSub
def detChar (n : ℕ) (χ : Formalism.L2.Host.HChar E) : UA E n →* ℂˣ := (chiDet n χ).comp (UA E n).subtype
def detFn (n : ℕ) (χ : Formalism.L2.Host.HChar E) : UA E n → ℂ := fun g => detChar n χ g
theorem RU_detFn (χ : Formalism.L2.Host.HChar E) (x : UA E n) : RU E n x (detFn n χ) = (detChar n χ x : ℂ) • detFn n χ := by
  funext g
  simp [detFn, mul_comm]
theorem detFn_ne_zero (χ : Formalism.L2.Host.HChar E) : detFn n χ ≠ 0 := fun h => (detChar n χ 1).ne_zero (congrFun h 1)
omit [IsCMField E] in

theorem continuous_map_pFin : Continuous (GeneralLinearGroup.map (pFin E) : GA E n → GL (Fin n) (Af E)) :=
  Continuous.units_map _ (continuous_id.matrix_map continuous_snd)
theorem detFn_mem (χ : Formalism.L2.Host.HChar E) : detFn n χ ∈ autU E n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Units.continuous_val.comp (χ.2.1.comp ((GeneralLinearGroup.continuous_det (n := Fin n)).comp
      continuous_subtype_val))
  · rintro γ ⟨δ, hδ⟩ g
    have : detChar n χ γ = 1 := (congrArg (chiDet n χ) hδ.symm).trans (chiDet_ratGL χ δ)
    simp [detFn, this]
  · have hc : Continuous fun k : finU E n => GeneralLinearGroup.map (pFin E) k.1.1 :=
      continuous_map_pFin.comp (continuous_subtype_val.comp continuous_subtype_val)
    have ho := (isOpen_ker_chiDet (a := n) χ).preimage hc
    have h0 : chiDet n χ (finGL E n (GeneralLinearGroup.map (pFin E) (1 : finU E n).1.1)) = 1 :=
      ((chiDet n χ).comp ((finGL E n).comp (GeneralLinearGroup.map (pFin E)))).map_one
    refine isOpen_stab_of_mem_nhds ((RU E n).comp (finU E n).subtype) (detFn n χ) ?_
    refine Filter.mem_of_superset (ho.mem_nhds h0) fun k hk => ?_
    have h1 : finGL E n (GeneralLinearGroup.map (pFin E) k.1.1) = k.1.1 :=
      ga_ext (by rw [pInf_finGL]; exact (MonoidHom.mem_ker.1 k.2).symm) (pFin_finGL _)
    have h2 : detChar n χ k = 1 := (congrArg (chiDet n χ) h1.symm).trans hk
    change RU E n k (detFn n χ) = _
    rw [RU_detFn, h2, Units.val_one, one_smul]
  · refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {detFn n χ}) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨(detChar n χ k.1 : ℂˣ), (RU_detFn χ k.1).symm⟩
variable (n) in

def AutSub.ofChar (χ : Formalism.L2.Host.HChar E) : AutSub E n where
  V := Submodule.span ℂ {detFn n χ}
  isAut := ⟨fun _ h => (Submodule.span_singleton_le_iff_mem _ _).2 (detFn_mem χ) h, fun x φ h => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
      rw [map_smul, RU_detFn]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)),
    fun h => detFn_ne_zero χ (Submodule.span_singleton_eq_bot.1 h),
    fun _ hW _ => (nonzero_span_atom _ (detFn_ne_zero χ)).le_iff.1 hW⟩
variable (E n) in

def AutSub.triv : AutSub E n := ⟨Submodule.span ℂ {(fun _ => 1 : UA E n → ℂ)}, isAutRepU_const⟩
variable (E n) in

def AU : Type := Quotient (AutSub.setoid E n)
namespace AU
def mk (π : AutSub E n) : AU E n := Quotient.mk _ π
theorem mk_surjective : Function.Surjective (mk : AutSub E n → AU E n) := Quotient.mk_surjective
instance : Inhabited (AU E n) := ⟨mk (AutSub.triv E n)⟩
def mult (π : AU E n) : ℕ := Quotient.liftOn π AutSub.mult fun _ _ h => AutSub.Iso.mult_eq h
@[simp] theorem mult_mk (π : AutSub E n) : (mk π).mult = π.mult := rfl
def Sph (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  Quotient.liftOn π (fun π => IsUnramU π.V w) fun _ _ h =>
    propext ⟨AutSub.Iso.isUnramU h, AutSub.Iso.isUnramU (Setoid.symm h)⟩
@[simp] theorem sph_mk (π : AutSub E n) (w : HeightOneSpectrum (𝓞 E)) : (mk π).Sph w ↔ IsUnramU π.V w := Iff.rfl
def IsLoc (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) (σ : Irr (GL (Fin n) (w.adicCompletion E))) : Prop :=
  Quotient.liftOn₂ π σ (fun π σ => π.IsLocComp w σ) fun _ _ _ _ h h' =>
    propext ⟨fun x => x.congr h h', fun x => x.congr (Setoid.symm h) (Setoid.symm h')⟩
@[simp] theorem isLoc_mk (π : AutSub E n) (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin n) (w.adicCompletion E))) :
    (mk π).IsLoc w (Quotient.mk _ σ) ↔ π.IsLocComp w σ := Iff.rfl
def loc (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) : Irr (GL (Fin n) (w.adicCompletion E)) :=
  Classical.epsilon (π.IsLoc w)
theorem IsLoc.loc {π : AU E n} {w : HeightOneSpectrum (𝓞 E)} {σ : Irr (GL (Fin n) (w.adicCompletion E))}
    (h : π.IsLoc w σ) : π.IsLoc w (π.loc w) := Classical.epsilon_spec ⟨σ, h⟩
def IsSat (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) (α : Fin (n / 2) → ℂˣ) : Prop :=
  Quotient.liftOn π (·.IsSat w α) fun _ _ h => propext ⟨AutSub.Iso.isSat h, AutSub.Iso.isSat (Setoid.symm h)⟩
@[simp] theorem isSat_mk (π : AutSub E n) (w : HeightOneSpectrum (𝓞 E)) (α : Fin (n / 2) → ℂˣ) :
    (mk π).IsSat w α ↔ π.IsSat w α := Iff.rfl
def satVec (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) : Fin (n / 2) → ℂˣ := Classical.epsilon (π.IsSat w)
theorem IsSat.satVec {π : AU E n} {w : HeightOneSpectrum (𝓞 E)} {α : Fin (n / 2) → ℂˣ} (h : π.IsSat w α) :
    π.IsSat w (π.satVec w) := Classical.epsilon_spec ⟨α, h⟩
def sat (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) : Multiset ℂ := Finset.univ.val.map fun i => (π.satVec w i : ℂ)
theorem sat_card (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) : Multiset.card (π.sat w) = n / 2 := by
  simp [sat]
def HasWt (π : AU E n) (τ : E →+* ℂ) (lam : DomWeight n) : Prop :=
  Quotient.liftOn π (fun π => HasWeightAt π.V τ lam) fun _ _ h =>
    propext ⟨AutSub.Iso.isCompAlong h, AutSub.Iso.isCompAlong (Setoid.symm h)⟩
theorem HasWt.conjugate {π : AU E n} {τ : E →+* ℂ} {lam : DomWeight n} (h : π.HasWt τ lam) :
    π.HasWt (ComplexEmbedding.conjugate τ) lam.dual := by
  obtain ⟨π, rfl⟩ := mk_surjective π
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : lam.dual = lam := by
      cases lam
      unfold DomWeight.dual
      congr 1
      exact Subsingleton.elim _ _
    obtain ⟨hi, f, h0, h1, h2⟩ := h
    rw [e]
    refine ⟨hi, f, h0, h1, fun x v => Eq.trans ?_ (h2 ⟨x.1, GlobalTheory.DefiniteBC.embU_conjugate τ ▸ x.2⟩ v)⟩
    exact congrArg (fun g => f (GlobalTheory.Branching.sqRep ℂ 0 lam g v)) (Subsingleton.elim _ _)
  · exact GlobalTheory.DefiniteBC.hasWeightAt_conjugate hn h
def wt (π : AU E n) : Wt E n := fun v => @Classical.epsilon _ ⟨zeroWt n⟩ (π.HasWt v.embedding)
theorem HasWt.wt {π : AU E n} {τ : E →+* ℂ} {lam : DomWeight n} (h : π.HasWt τ lam) : π.HasWt τ (π.wt.at τ) := by
  have key : ∀ (v : InfinitePlace E) (mu : DomWeight n), π.HasWt v.embedding mu → π.HasWt v.embedding (π.wt v) :=
    fun v mu hmu => Classical.epsilon_spec (p := π.HasWt v.embedding) ⟨mu, hmu⟩
  unfold Wt.at
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · have := key (InfinitePlace.mk τ) lam (by rw [e]; exact h)
    rw [e] at this
    rwa [if_pos e]
  · have := (key (InfinitePlace.mk τ) lam.dual (by rw [e]; exact h.conjugate)).conjugate
    rw [e, ComplexEmbedding.involutive_conjugate E τ] at this
    rwa [if_neg (by rw [e]; exact conjugate_ne τ)]
def ofChar (n : ℕ) (χ : Formalism.L2.Host.HChar E) : AU E n := mk (AutSub.ofChar n χ)
end AU
example (τ : E →+* ℂ) : infW (Wt.ofFam fun _ => zeroWt 2) τ = {1 / 2, -1 / 2} := by
  rw [infW, Wt.at_ofFam fun _ => by simp [zeroWt, DomWeight.dual]; rfl]
  simp [infOfWeight, zeroWt]
  norm_num
  rfl
section Par
variable {LP : HeightOneSpectrum (𝓞 E) → Type}
def locPar (rc : ∀ w m, SmIrr (GL (Fin m) (w.adicCompletion E)) → LP w) (π : AU E n) (w : HeightOneSpectrum (𝓞 E)) : LP w :=
  rc w n (π.loc w).out
end Par
section Host
open Formalism.MainNotions.N GlobalTheory.DefiniteBC
attribute [local instance] host_isCMField
variable {R : Ranks} (H : Host R)
abbrev HostAU (_j : ℕ) : Type := AU H.E R.nV
abbrev HostWt (_j : ℕ) : Type := Wt H.E R.nV
variable {H} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
def nbc (rc : RecMap A) (emb : ∀ i, A.AV i → HostAU H (N.j i)) (inj : ∀ i, Function.Injective (emb i))
    (loc : ∀ i (P : A.AV i) w, A.locV i P w = locPar rc (emb i P) w)
    (sat : ∀ i (P : A.AV i) w, A.satV i P w = (emb i P).sat w)
    (sph : ∀ i (P : A.AV i) w, ¬ IsSplitPl H w → (emb i P).Sph w)
    (inf : ∀ i (P : A.AV i), A.infWt i = infW (emb i P).wt) : NBC A where
  AU := HostAU H
  multAU _ := AU.mult
  sphAU _ := AU.Sph
  locAU _ := locPar rc
  satAU _ := AU.sat
  satAU_card _ := AU.sat_card
  Wt := HostWt H
  infW _ := infW
  infW_card _ := infW_card
  wtAU _ := AU.wt
  infW_alg _ := infW_alg
  embAV := emb
  embAV_inj := inj
  embAV_loc := loc
  embAV_sat := sat
  embAV_sph := sph
  embAV_inf := inf
end Host
end GlobalTheory.DefU
end


