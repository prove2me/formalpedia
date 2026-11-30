-- Prove2me | solution 1 for P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_gap_87ca5f678d94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:00:24.151629+00:00
-- url     : https://prove2.me/submissions/f5abdc59-0268-4135-aee8-cb27d275fc2e

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b8.hex_8e.Thm_Formalism_L2_SG_BesselSplit_trans_of_steps
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_26.hex_13.Thm_Formalism_L2_S_Pv_Mom_psiGenPI_const
import Theorems.hex_69.hex_63.Thm_Formalism_L2_S_Pv_Mom_psiGen_const
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_a1.hex_94.Thm_Formalism_MainNotions_BridgeCS3d_isBesselMapSm_iff
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_02.hex_12.Thm_Formalism_MainNotions_BridgeCSB_muSHaar_of
import Theorems.hex_4b.hex_14.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_fdegH_eq
import Theorems.hex_2c.hex_0a.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_schurH
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kstable_Hpk
import Theorems.hex_9d.hex_67.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_zero
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    (hBP : Formalism.L2.SG.BesselSplit.BesselBranching) (hPC : Formalism.L2.SG.BesselSplit.PeriodCont) (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred)
    (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hT : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ParamTieG D Cn) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by
  intro hH τ w w' θ W hW lam' hl A hA hTw v hv
  obtain ⟨hka, hG0⟩ := hT hH
  obtain ⟨h, hgap, hok⟩ := hG0 τ lam' hl hA.1
  have hW' := hW
  obtain ⟨hc1, -, hz, -, hTz, -, hG, hUW, -, -, -, hN, hq, -⟩ := hW'
  have hTpos : 0 < Tz D.R.k D.R.rS W.z := by rw [hTz]; exact hTw
  have hA' := hA
  obtain ⟨hHC, hDSH, hB, -, hv0s, hv0ne, -, hcN, hl2, -, -⟩ := hA'

  have hκtop : kapN D θ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hκ0 : kapN D θ ≠ 0 := by
    intro h0
    have hμN : W.μN = 0 := by rw [hN, h0]; unfold haarLie; rw [zero_smul]
    have hS0 : muS W.μW W.μN = 0 := by unfold muS; rw [hμN, Measure.prod_zero, Measure.map_zero]
    have h1 := hq (fun _ => 1) measurable_const
    rw [hS0] at h1
    simp at h1
    exact hG.2.1 h1
  have hNH : IsHaarOn (Nset D.R.k D.R.rS) W.μN := by
    rw [hN]; exact Formalism.MainNotions.BridgeCSB.haarLieN _ _ _ hκ0 hκtop

  set c1 : ℂ := ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) with hc1def
  have hc1ne : c1 ≠ 0 := by
    have e : (2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) = 2 * kaS D := by
      unfold kaS gg; ring
    rw [hc1def, e]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hB1 : IsBesselMapSm W.z (psi D.R.k D.R.rS W.z c1) A.σ W.π A.B := hB
  have hσ : IsURepOn (UH (Hpk D.R.k D.R.rS)) A.σ := Formalism.MainNotions.LowestKTypeMultiplicity.urep_of_DS hDSH

  have hDSH2 := hDSH
  obtain ⟨PD, hPD, hDSd⟩ := hDSH2
  obtain ⟨S, hS⟩ := hDSd.2.2.2.2.2.1
  obtain ⟨v1, hv1S, hv10, -⟩ := hS.2.2.2.1
  set w0 : A.H := ((‖v1‖⁻¹ : ℝ) : ℂ) • v1 with hw0def
  have hw0 : IsLowUnitH D.R.k D.R.rS (epsSH D.R) lam' A.σ w0 := by
    refine ⟨PD, hPD, ?_, ?_⟩
    · rw [hw0def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv10)
    · exact (le_sSup (show S ∈ {S | IsKTypeOf (epsSH D.R) _ (lowK (epsSH D.R) lam') S} from hS)) (S.smul_mem _ hv1S)
  have hw0sm : IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ w0 :=
    hI.2.2.1 _ _ (epsSH D.R) lam' A.H A.σ hHC hDSH w0
      ⟨S, hS.1, S.smul_mem _ hv1S, Formalism.MainNotions.LowestKTypeMultiplicity.kstable_Hpk hPD hS.2.1⟩
  have hsmx : ∀ x ∈ UH (Hpk D.R.k D.R.rS), IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ (A.σ x w0) :=
    fun x hx => Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hw0sm hx

  have hSide : Formalism.FourierDecayAlt.ThreeDimData.Side D.R.k D.R.rS (epsSH D.R) lam' h A.σ w0 W.z c1 (fun i => ((D.hcW w τ).u i : ℝ))
      W.π W.μW W.μN W.μG W.νS :=
    ⟨hHC, hDSH, hgap, hok, hw0, hz, hTpos, hc1ne, hc1, hUW, hNH, hG, hq⟩
  obtain ⟨l, hlB, hla, hlb⟩ := hAt hI _ _ _ _ h A.H A.σ w0 W.Wp W.z c1 _ W.π W.μW W.μN W.μG W.νS hSide

  have hS'0 := Formalism.MainNotions.BridgeCSB.muSHaar_of D τ w w' θ W hW
  have hae0 : ∀ᵐ y ∂W.νS, Matrix.of y ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact Formalism.MainNotions.BesselShellMomentBounds.quot_conc W.z W.μG _ W.νS hG hS'0 hq

  have hNt : Nontrivial W.Wp := by obtain ⟨g, -, hU⟩ := hc1; exact hU.1
  have hBnz : ∃ x ∈ smoothVecs (k := D.R.k) (r := D.R.rS) A.σ, A.B x ≠ 0 := by
    by_contra hc
    push_neg at hc
    have hz0 : l2SG W.νS A.Φ = 0 := by
      unfold l2SG
      refine (lintegral_congr_ae ?_).trans (lintegral_zero)
      filter_upwards [hae0] with y hy
      show (‖A.B (A.σ (Matrix.of y) A.v0)‖₊ : ℝ≥0∞) ^ 2 = 0
      rw [hc _ (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hv0s hy)]
      simp
    rw [hl2] at hz0
    have hm0 : 0 < A.cN * (Module.finrank ℂ W.Wp : ℝ) := mul_pos hcN (by exact_mod_cast Module.finrank_pos)
    exact (ENNReal.ofReal_pos.2 hm0).ne' hz0
  obtain ⟨v1', hv1', v2', hv2', hne0⟩ := hBP _ _ (epsSH D.R) lam' A.H A.σ W.z (fun _ => c1) _ W.Wp W.π W.μW W.μN
    hHC hDSH hz hTpos (fun _ => hc1ne) hc1 hUW hNH ⟨A.B, by rw [psiGen_const]; exact hB1, hBnz⟩
  have hw0ne : w0 ≠ 0 := by
    intro h0; obtain ⟨-, -, hn, -⟩ := hw0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨x, hx, x₀, hx₀, hne⟩ := Formalism.L2.SG.BesselSplit.trans_of_steps hPC hSI hHC hDSH hz hTpos hc1 hUW hNH
    hw0sm hw0ne hsmx hv1' hv2' hne0
  unfold Formalism.L2.SG.BesselSplit.beOp Formalism.L2.SG.BesselSplit.beInt at hne
  rw [psiGen_const] at hne
  have hadm : Formalism.FourierDecayAlt.ThreeDimData.IsAdm A.σ w0 (A.σ x₀ w0) := Or.inl (Submodule.subset_span ⟨x₀, hx₀, rfl⟩)
  obtain ⟨-, heq⟩ := hla (A.σ x w0) (hsmx x hx) (A.σ x₀ w0) hadm
  have hlv : l (A.σ x₀ w0) ≠ 0 := by
    intro h0
    apply hne
    rw [heq, h0]
    ext y
    simp

  obtain ⟨d, hd, hSch⟩ := Formalism.MainNotions.DiscreteSeriesInnerProducts.schurH A.σ hDSH hG
  have hfd : ∀ u : A.H, u ≠ 0 → fdegH W.μG A.σ u = d :=
    fun u hu => Formalism.MainNotions.DiscreteSeriesInnerProducts.fdegH_eq hd (fun v w v' w' => (hSch v w v' w').2) hu
  have hl0 : l 0 = 0 := by
    have := hlB.2.1 0 0 (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_zero)
    simpa using this
  have hlp : 0 < ‖l (A.σ x₀ w0)‖ ^ 2 := by positivity
  have hl2l : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u →
      l2SG W.νS (fun g => l (A.σ g u)) = ENNReal.ofReal (‖u‖ ^ 2 / d) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      unfold l2SG
      simp [hl0]
    · have e := hlb u hu hu0 _ hadm
      have e2 : ENNReal.ofReal (‖u‖ ^ 2 * ‖l (A.σ x₀ w0)‖ ^ 2 / fdegH W.μG A.σ u) =
          ENNReal.ofReal (‖l (A.σ x₀ w0)‖ ^ 2) * ENNReal.ofReal (‖u‖ ^ 2 / d) := by
        rw [hfd u hu0, ← ENNReal.ofReal_mul hlp.le]
        congr 1
        ring
      erw [e2] at e
      exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hlp).ne' ENNReal.ofReal_ne_top).1 e

  obtain ⟨α, β, hαβ, hrel⟩ := hI.2.2.2 _ _ (epsSH D.R) lam' A.H A.σ W.z (fun _ => c1) _ W.Wp W.π hHC hDSH hz hTpos
    (fun _ => hc1ne) hc1 A.B l (by rw [psiGenPI_const]; exact (Formalism.MainNotions.BridgeCS3d.isBesselMapSm_iff _ _ _ _ _).mp hB1)
    (by rw [psiGenPI_const]; exact hlB)
  have hα : α ≠ 0 := by
    intro h0
    rcases hαβ with h1 | h1
    · exact h1 h0
    · have e := hrel _ (hsmx x₀ hx₀)
      rw [h0, zero_smul, zero_add] at e
      exact hlv ((smul_eq_zero.1 e).resolve_left h1)
  have hBl : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u → A.B u = (-(β / α)) • l u := by
    intro u hu
    have e := hrel u hu
    have e2 : α • A.B u = -(β • l u) := eq_neg_of_add_eq_zero_left e
    calc A.B u = α⁻¹ • (α • A.B u) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = α⁻¹ • (-(β • l u)) := by rw [e2]
      _ = (-(β / α)) • l u := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]

  have hS' := Formalism.MainNotions.BridgeCSB.muSHaar_of D τ w w' θ W hW
  have hae : ∀ᵐ y ∂W.νS, Matrix.of y ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact Formalism.MainNotions.BesselShellMomentBounds.quot_conc W.z W.μG _ W.νS hG hS' hq
  have hl2B : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u →
      l2SG W.νS (fun g => A.B (A.σ g u)) = ENNReal.ofReal (‖-(β / α)‖ ^ 2) * ENNReal.ofReal (‖u‖ ^ 2 / d) := by
    intro u hu
    rw [← hl2l u hu]
    unfold l2SG
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hBl _ (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hu hy), nnnorm_smul, ENNReal.coe_mul, mul_pow,
      Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq]
  have hΦ : l2SG W.νS A.Φ = l2SG W.νS (fun g => A.B (A.σ g A.v0)) := rfl
  rw [hΦ, hl2B v hv, hl2B A.v0 hv0s, ← Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq A.v0, ← Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq v,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
end Formalism.L2.S.Pv.Mom
