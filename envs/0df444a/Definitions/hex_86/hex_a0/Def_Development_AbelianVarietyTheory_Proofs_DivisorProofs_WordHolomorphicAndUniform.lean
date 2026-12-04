-- Prove2me | Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T21:04:43.357133+00:00
-- url     : https://prove2.me/theorems/86a02c9b-34e4-5ab0-8b55-f046c0769456
-- title:
--   Word Holomorphic And Uniform
-- statement:
--   Definitions and structural lemmas for Word Holomorphic And Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_2d.hex_60.Thm_GlobalTheory_FockCompare_WeylCreate_foldr_zero
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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


set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
namespace GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable (σ J) in

def SmoothLines (f : GAd σ J → ℂ) : Prop :=
  ∀ (k : ℕ) (γ : Fin k → ℝ → GAd σ J), (∀ i, IsRealLine σ J (γ i)) → ∀ g,
    ContDiff ℝ ∞ fun t : Fin k → ℝ => f (g * (List.ofFn fun i => γ i (t i)).prod)
theorem smoothLines_add {f h : GAd σ J → ℂ} (hf : SmoothLines σ J f) (hh : SmoothLines σ J h) :
    SmoothLines σ J (f + h) := fun k γ hγ g => (hf k γ hγ g).add (hh k γ hγ g)
theorem smoothLines_smul {f : GAd σ J → ℂ} (c : ℂ) (hf : SmoothLines σ J f) :
    SmoothLines σ J (c • f) := fun k γ hγ g => (hf k γ hγ g).const_smul c
theorem smoothLines_zero : SmoothLines σ J (0 : GAd σ J → ℂ) := fun _ _ _ _ => contDiff_const
theorem differentiable_line {f : GAd σ J → ℂ} (hf : SmoothLines σ J f) {γ : ℝ → GAd σ J}
    (hγ : IsRealLine σ J γ) (g : GAd σ J) : Differentiable ℝ fun t => f (g * γ t) := by
  have h1 := (hf 1 (fun _ => γ) (fun _ => hγ) g).differentiable (by simp)
  have h2 : Differentiable ℝ fun t : ℝ => (fun _ : Fin 1 => t) := differentiable_pi.2 fun _ => differentiable_id
  have := h1.comp h2
  simpa [Function.comp_def] using this
theorem lineDer_add {f h : GAd σ J → ℂ} (hf : SmoothLines σ J f) (hh : SmoothLines σ J h) {γ : ℝ → GAd σ J}
    (hγ : IsRealLine σ J γ) : lineDer γ (f + h) = lineDer γ f + lineDer γ h := by
  funext g
  simp only [lineDer, Pi.add_apply]
  exact deriv_add (differentiable_line hf hγ g 0) (differentiable_line hh hγ g 0)
theorem lineDer_smul (c : ℂ) (f : GAd σ J → ℂ) (γ : ℝ → GAd σ J) : lineDer γ (c • f) = c • lineDer γ f := by
  funext g
  simp only [lineDer, Pi.smul_apply, smul_eq_mul]
  exact congrFun (deriv_const_mul_field' (𝕜 := ℝ) (v := fun t => f (g * γ t)) c) 0
theorem smoothLines_lineDer {f : GAd σ J → ℂ} (hf : SmoothLines σ J f) {γ₀ : ℝ → GAd σ J}
    (hγ₀ : IsRealLine σ J γ₀) : SmoothLines σ J (lineDer γ₀ f) := by
  intro k γ hγ g
  let γ' : Fin (k + 1) → ℝ → GAd σ J := Fin.snoc (α := fun _ => ℝ → GAd σ J) γ γ₀
  have hγ' : ∀ i, IsRealLine σ J (γ' i) := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [γ'] using hγ₀
    · simpa [γ'] using hγ j
  have hΦ := hf (k + 1) γ' hγ' g
  have hsn : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (k + 1) → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using contDiff_snd
    · simp only [Fin.snoc_castSucc]
      exact (contDiff_apply ℝ ℝ j).comp contDiff_fst
  let Ψ : (Fin k → ℝ) × ℝ → ℂ := fun p => f (g * (List.ofFn fun i => γ i (p.1 i)).prod * γ₀ p.2)
  have hΨe : Ψ = (fun t' : Fin (k + 1) → ℝ => f (g * (List.ofFn fun i => γ' i (t' i)).prod)) ∘
      (fun p : (Fin k → ℝ) × ℝ => (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (k + 1) → ℝ)) := by
    funext p
    simp only [Ψ, Function.comp_apply]
    rw [List.ofFn_succ']
    simp [γ', List.prod_concat, mul_assoc]
  have hΨ : ContDiff ℝ ∞ Ψ := hΨe ▸ hΦ.comp hsn
  have key : ∀ t : Fin k → ℝ, lineDer γ₀ f (g * (List.ofFn fun i => γ i (t i)).prod) =
      fderiv ℝ Ψ (t, 0) ((0 : Fin k → ℝ), (1 : ℝ)) := fun t => by
    have hd : HasFDerivAt Ψ (fderiv ℝ Ψ (t, 0)) (t, 0) :=
      ((hΨ.differentiable (by simp)) _).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => (t, s)) ((0 : Fin k → ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id 0)
    exact (hd.comp_hasDerivAt 0 hl).deriv
  simp only [key]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ Ψ) := hΨ.fderiv_right (m := ∞) (by simp)
  exact (h2.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
theorem smoothLines_foldr {f : GAd σ J → ℂ} (hf : SmoothLines σ J f) :
    ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) → SmoothLines σ J (l.foldr lineDer f)
  | [], _ => hf
  | γ :: l, hl => smoothLines_lineDer (smoothLines_foldr hf l fun γ' h => hl γ' (List.mem_cons_of_mem _ h))
      (hl γ List.mem_cons_self)
theorem foldr_add {f h : GAd σ J → ℂ} (hf : SmoothLines σ J f) (hh : SmoothLines σ J h) :
    ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) →
      l.foldr lineDer (f + h) = l.foldr lineDer f + l.foldr lineDer h
  | [], _ => rfl
  | γ :: l, hl => by
    have hl' : ∀ γ' ∈ l, IsRealLine σ J γ' := fun γ' h => hl γ' (List.mem_cons_of_mem _ h)
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, foldr_add hf hh l hl']
    exact lineDer_add (smoothLines_foldr hf l hl') (smoothLines_foldr hh l hl') (hl γ List.mem_cons_self)
theorem foldr_smul (c : ℂ) (f : GAd σ J → ℂ) :
    ∀ l : List (ℝ → GAd σ J), l.foldr lineDer (c • f) = c • l.foldr lineDer f
  | [] => rfl
  | γ :: l => by rw [List.foldr_cons, List.foldr_cons, foldr_smul c f l, lineDer_smul]
theorem foldr_zero : ∀ l : List (ℝ → GAd σ J), l.foldr lineDer (0 : GAd σ J → ℂ) = 0 := fun l => by
  simpa using foldr_smul (0 : ℂ) (0 : GAd σ J → ℂ) l
theorem norm_lp_one (a : lp (fun _ : ℕ => ℂ) 1) : ‖a‖ = ∑' n, ‖a n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp
theorem summable_lp_one (a : lp (fun _ : ℕ => ℂ) 1) : Summable fun n => ‖a n‖ := by
  simpa using (lp.memℓp a).summable (by simp)
theorem summable_pair (a : lp (fun _ : ℕ => ℂ) 1) {y : ℕ → ℂ} {M : ℝ} (hy : ∀ n, ‖y n‖ ≤ M) :
    Summable fun n => a n * y n :=
  Summable.of_norm_bounded ((summable_lp_one a).mul_right M) fun n => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)
theorem norm_pair_le (a : lp (fun _ : ℕ => ℂ) 1) {y : ℕ → ℂ} {M : ℝ} (hy : ∀ n, ‖y n‖ ≤ M) :
    ‖∑' n, a n * y n‖ ≤ ‖a‖ * M := by
  rw [norm_lp_one]
  refine tsum_of_norm_bounded ((summable_lp_one a).hasSum.mul_right M) fun n => ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)
def pairLin {y : ℕ → ℂ} {M : ℝ} (hy : ∀ n, ‖y n‖ ≤ M) : lp (fun _ : ℕ => ℂ) 1 →ₗ[ℂ] ℂ where
  toFun a := ∑' n, a n * y n
  map_add' a b := by
    have e : ∀ n, (a + b : lp (fun _ : ℕ => ℂ) 1) n * y n = a n * y n + b n * y n := fun n => by
      rw [lp.coeFn_add, Pi.add_apply, add_mul]
    simp only [e]
    exact (summable_pair a hy).tsum_add (summable_pair b hy)
  map_smul' c a := by
    have e : ∀ n, (c • a : lp (fun _ : ℕ => ℂ) 1) n * y n = c * (a n * y n) := fun n => by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [e, RingHom.id_apply, smul_eq_mul]
    exact tsum_mul_left
def pairCLM {y : ℕ → ℂ} {M : ℝ} (hy : ∀ n, ‖y n‖ ≤ M) : lp (fun _ : ℕ => ℂ) 1 →L[ℂ] ℂ :=
  (pairLin hy).mkContinuous M fun a => by rw [mul_comm]; exact norm_pair_le a hy
variable (σ J) in

def smoothSub : Submodule ℂ (GAd σ J → ℂ) where
  carrier := {f | SmoothLines σ J f}
  add_mem' hf hh := smoothLines_add hf hh
  zero_mem' := smoothLines_zero
  smul_mem' c _ hf := smoothLines_smul c hf
def wordEval (l : List (ℝ → GAd σ J)) (hl : ∀ γ ∈ l, IsRealLine σ J γ) (g : GAd σ J) : smoothSub σ J →ₗ[ℂ] ℂ where
  toFun f := l.foldr lineDer (f : GAd σ J → ℂ) g
  map_add' f h := by
    simp only [Submodule.coe_add, foldr_add f.2 h.2 l hl, Pi.add_apply]
  map_smul' c f := by
    simp only [Submodule.coe_smul, foldr_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
def wseq (l : List (ℝ → GAd σ J)) (f : GAd σ J → ℂ) (g : ℕ → GAd σ J) (k : ℕ) : ℂ :=
  l.foldr lineDer f (g k) * ((((height σ J (g k) : ℝ)) ^ k : ℝ) : ℂ)⁻¹
def seqSub (l : List (ℝ → GAd σ J)) (hl : ∀ γ ∈ l, IsRealLine σ J γ) (g : ℕ → GAd σ J) :
    Submodule ℂ (GAd σ J → ℂ) where
  carrier := {f | SmoothLines σ J f ∧ ∃ M, ∀ k, ‖wseq l f g k‖ ≤ M}
  add_mem' := by
    rintro f h ⟨hf, M, hM⟩ ⟨hh, M', hM'⟩
    refine ⟨smoothLines_add hf hh, M + M', fun k => ?_⟩
    have e : wseq l (f + h) g k = wseq l f g k + wseq l h g k := by
      simp only [wseq, foldr_add hf hh l hl, Pi.add_apply, add_mul]
    rw [e]; exact (norm_add_le _ _).trans (add_le_add (hM k) (hM' k))
  zero_mem' := ⟨smoothLines_zero, 0, fun k => by simp [wseq, foldr_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, M, hM⟩
    refine ⟨smoothLines_smul c hf, ‖c‖ * M, fun k => ?_⟩
    have e : wseq l (c • f) g k = c * wseq l f g k := by
      simp only [wseq, foldr_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [e, norm_mul]; exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
def seqLin (l : List (ℝ → GAd σ J)) (hl : ∀ γ ∈ l, IsRealLine σ J γ) (g : ℕ → GAd σ J)
    (a : lp (fun _ : ℕ => ℂ) 1) : seqSub l hl g →ₗ[ℂ] ℂ where
  toFun f := ∑' k, a k * wseq l (f : GAd σ J → ℂ) g k
  map_add' f h := by
    obtain ⟨hf, M, hM⟩ := f.2
    obtain ⟨hh, M', hM'⟩ := h.2
    have e : ∀ k, a k * wseq l ((f + h : seqSub l hl g) : GAd σ J → ℂ) g k =
        a k * wseq l (f : GAd σ J → ℂ) g k + a k * wseq l (h : GAd σ J → ℂ) g k := fun k => by
      simp only [Submodule.coe_add, wseq, foldr_add hf hh l hl, Pi.add_apply, add_mul, mul_add]
    simp only [e]
    exact (summable_pair a hM).tsum_add (summable_pair a hM')
  map_smul' c f := by
    have e : ∀ k, a k * wseq l ((c • f : seqSub l hl g) : GAd σ J → ℂ) g k =
        c * (a k * wseq l (f : GAd σ J → ℂ) g k) := fun k => by
      simp only [Submodule.coe_smul, wseq, foldr_smul, Pi.smul_apply, smul_eq_mul]; ring
    simp only [e, RingHom.id_apply, smul_eq_mul]
    exact tsum_mul_left
end GlobalTheory.WeakHolFamily
namespace GlobalTheory.WeakHolFamily
end GlobalTheory.WeakHolFamily


