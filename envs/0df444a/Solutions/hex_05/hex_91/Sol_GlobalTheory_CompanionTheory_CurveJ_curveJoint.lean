-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CurveJ.curveJoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:41:25.176831+00:00
-- url     : https://prove2.me/submissions/e5d06a23-37b9-4678-a2b8-c05b0feeac79

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_5c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnUncurryOfFrame
import Definitions.hex_15.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordSmooth
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_CompanionTheory_CurveJ_contDiffOn_uncurry_of_frame
import Theorems.hex_48.hex_93.Thm_GlobalTheory_CompanionTheory_CurveJ_Rw_append
import Theorems.hex_a8.hex_48.Thm_GlobalTheory_CompanionTheory_CurveJ_bound3
import Theorems.hex_14.hex_f5.Thm_GlobalTheory_CompanionTheory_CurveJ_sup_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2d.hex_ec.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_sum_eps
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_32.hex_ed.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_toG_val
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_55.hex_bd.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_isOpen_GLs
import Theorems.hex_92.hex_99.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiffOn_uncurry_of_frame
import Theorems.hex_41.hex_53.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiff_eps
import Theorems.hex_91.hex_76.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_isOpen_dom
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_sum_eps
import Theorems.hex_05.hex_71.Thm_GlobalTheory_CompanionTheory_WaveK_Base_RwLinPf_rwLin
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_CompanionTheory_WaveK_Base_RwLinPf_word_smooth
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.ByParts.toG_val
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CurveJ
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.WaveCp.Frame (eps contDiff_eps sum_eps isOpen_dom)
open GlobalTheory.CompanionTheory.WaveK.Base.RwLinPf (rwLin word_smooth)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CurveJ
theorem _root_.solution : CurveJoint := by
  intro n _ _ μ _ V _ _ _ U _ _ hS hSob hD
  obtain ⟨S, C, hb'⟩ := sup_bound hS n μ
  have hb := hb' V
  have hs : ∀ j t w, Sob μ (Rw w (U j t)) := fun j t w =>
    ⟨word_smooth (hSob j t).1 w, fun w' => by rw [Rw_append]; exact (hSob j t).2 _⟩
  have hdt : ∀ j w t, ∀ x ∈ GLs n, HasDerivAt (fun s => Rw w (U j s) x) (Rw w (U (j + 1) t) x) t := by
    intro j w t x hx
    rw [hasDerivAt_iff_isLittleO]
    have ho : (fun s : ℝ => C * ∑ w' ∈ S, ‖cls μ (Rw w' (Rw w (U j s))) - cls μ (Rw w' (Rw w (U j t))) -
        (s - t) • cls μ (Rw w' (Rw w (U (j + 1) t)))‖) =o[𝓝 t] fun s => s - t := by
      refine IsLittleO.const_mul_left (IsLittleO.fun_sum fun w' _ => ?_) C
      have h1 := hasDerivAt_iff_isLittleO.1 (hD j (w' ++ w) t)
      simpa only [Rw_append] using h1.norm_left
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)) ho
    rw [one_mul]
    exact (bound3 hb (hs j s w) (hs j t w) (hs (j + 1) t w) (s - t) hx).trans (le_abs_self _)
  have hcont : ∀ j w, ContinuousOn (Function.uncurry fun t x => Rw w (U j t) x)
      (Set.univ ×ˢ GLs n) := by
    rintro j w ⟨t, x⟩ ⟨-, hx⟩
    have hx' : x ∈ GLs n := hx
    set E : ℝ → ℝ := fun s => C * ∑ w' ∈ S, ‖cls μ (Rw w' (Rw w (U j s))) - cls μ (Rw w' (Rw w (U j t))) -
      (0 : ℝ) • cls μ (Rw w' (Rw w (U j t)))‖ with hE
    have hE0 : Tendsto E (𝓝 t) (𝓝 0) := by
      have e0 : (C * ∑ w' ∈ S, (0 : ℝ)) = 0 := by simp
      rw [← e0]
      refine Tendsto.const_mul C (tendsto_finset_sum _ fun w' _ => ?_)
      have h1 := (hD j (w' ++ w) t).continuousAt.tendsto
      have h2 := tendsto_iff_norm_sub_tendsto_zero.1 h1
      simpa only [zero_smul, sub_zero, Rw_append] using h2
    have hy : Tendsto (fun z : ℝ × Mat n => ‖Rw w (U j t) z.2 - Rw w (U j t) x‖) (𝓝 (t, x)) (𝓝 0) := by
      have h1 : ContinuousAt (Rw w (U j t)) x :=
        (word_smooth (hSob j t).1 w).continuousOn.continuousAt
          (GlobalTheory.CompanionTheory.LengthGL.isOpen_GLs.mem_nhds hx')
      have h2 : Tendsto (fun z : ℝ × Mat n => z.2) (𝓝 (t, x)) (𝓝 x) := continuous_snd.continuousAt
      exact tendsto_iff_norm_sub_tendsto_zero.1 (h1.tendsto.comp h2)
    have hup : Tendsto (fun z : ℝ × Mat n => E z.1 + ‖Rw w (U j t) z.2 - Rw w (U j t) x‖)
        (𝓝[Set.univ ×ˢ GLs n] (t, x)) (𝓝 0) := by
      have h2 : Tendsto (fun z : ℝ × Mat n => z.1) (𝓝 (t, x)) (𝓝 t) := continuous_fst.continuousAt
      simpa using ((hE0.comp h2).add hy).mono_left nhdsWithin_le_nhds
    unfold ContinuousWithinAt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
    filter_upwards [self_mem_nhdsWithin] with z hz
    have b := bound3 hb (hs j z.1 w) (hs j t w) (hs j t w) 0 hz.2
    rw [zero_smul, sub_zero] at b
    calc ‖Function.uncurry (fun t x => Rw w (U j t) x) z - Function.uncurry (fun t x => Rw w (U j t) x) (t, x)‖
        = ‖(Rw w (U j z.1) z.2 - Rw w (U j t) z.2) + (Rw w (U j t) z.2 - Rw w (U j t) x)‖ := by
          simp [Function.uncurry_def]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left b _)
  refine ⟨?_, fun j t x hx => hdt j [] t x hx⟩
  refine contDiffOn_uncurry_of_frame {h | ∃ j w, h = fun t => Rw w (U j t)} ?_ ?_ ?_ ?_ (U 0) ⟨0, [], rfl⟩
  · rintro h ⟨j, w, rfl⟩
    exact hcont j w
  · rintro h ⟨j, w, rfl⟩
    exact ⟨_, ⟨j + 1, w, rfl⟩, hdt j w⟩
  · rintro h ⟨j, w, rfl⟩ t x hx
    exact (GlobalTheory.CompanionTheory.RCalc.differentiableAt_of_smooth (word_smooth (hSob j t).1 w) hx).differentiableWithinAt
  · rintro h ⟨j, w, rfl⟩ p
    exact ⟨_, ⟨j, p :: w, rfl⟩, fun t x _ => rfl⟩
end GlobalTheory.CompanionTheory.CurveJ
