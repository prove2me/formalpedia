-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__of_at_81d6ae0f2020
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:59:34.745824+00:00
-- url     : https://prove2.me/submissions/56a5cbc0-8947-4ddd-8878-fd146d18e81d

import Definitions.hex_ff.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FamilyMomentBoundOfHypotheses
import Definitions.hex_7f.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomInt2
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_ce.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomMain
import Theorems.hex_86.hex_0f.Thm_Formalism_MainNotions_S_Pv_Mom_scale_turn
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_02.hex_12.Thm_Formalism_MainNotions_BridgeCSB_muSHaar_of
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ff.hex_99.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_unitary_rep
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_01.hex_e0.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_cayley_change
import Theorems.hex_7e.hex_bc.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_dsConjK_proved
import Theorems.hex_e0.hex_bb.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kinv_form
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kstable_Hpk
import Theorems.hex_e2.hex_6a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_laLeftS_proved
import Theorems.hex_03.hex_db.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_laRightK_proved
import Theorems.hex_3a.hex_6d.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_rp_repOfHC
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_a2.Thm_Formalism_MainNotions_S_Pv_Mom_bessel_smul
import Theorems.hex_87.hex_4d.Thm_Formalism_MainNotions_S_Pv_Mom_bessel_twist
import Theorems.hex_15.hex_7c.Thm_Formalism_MainNotions_S_Pv_Mom_twist_lintegral
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open NumberField Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.MainNotions.LowestKTypeMultiplicity
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hBS : BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn) (hM1 : LowKOneAt D large₂ C' Cl Cg cb Cu cT CT C0 Cn)
    (hSm : Formalism.MainNotions.LowestKTypeMultiplicity.KFinSmooth) (hQ : Formalism.MainNotions.LowestKTypeMultiplicity.QuotRightInv)
    (hLN : Formalism.MainNotions.S.Pv.QuotUniq.QuotLeftNorm) :
    MomNorm' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by
  intro hH τ w w' θ W hW lam' hl A hA hT hT'
  have hW' := hW
  obtain ⟨hc1, -, hz, -, hTz, -, hG, hUW, -, -, -, hN, hq, -⟩ := hW'
  have hTpos : 0 < Tz D.R.k D.R.rS W.z := by rw [hTz]; exact hT
  have hA' := hA
  obtain ⟨hHC, hDSH, hB, -, hv0s, hv0ne, ⟨PS, hPS, hv0low⟩, hcN, hl2, -, -⟩ := hA'
  obtain ⟨-, hπiso, -⟩ := rp_repOfHC _ _ W.z _ W.Wp W.π hz hTpos hc1
  have hNt : Nontrivial W.Wp := by obtain ⟨g, -, hU⟩ := hc1; exact hU.1
  have hσ : IsURepOn (UH (Hpk D.R.k D.R.rS)) A.σ := urep_of_DS hDSH
  obtain ⟨hone, hmul, hiso⟩ := Formalism.MainNotions.LeviCoordinates.discrete_series_unitary_rep hDSH
  have hS : IsHaarOn (Sset D.R.k D.R.rS W.z) (muS W.μW W.μN) := Formalism.MainNotions.BridgeCSB.muSHaar_of D τ w w' θ W hW
  set c1 : ℂ := ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) with hc1def
  have hB1 : IsBesselMapSm W.z (psi D.R.k D.R.rS W.z c1) A.σ W.π A.B := hB

  have hDSH2 := hDSH
  obtain ⟨PD, hPD, hDS'⟩ := hDSH2
  obtain ⟨hκ, hκe⟩ := cayley_change hPS hPD
  have hDS : IsDS (epsSH D.R) lam' (fun g => A.σ (PS⁻¹ * g * PS)) := by
    have := dsConjK_proved _ (epsSH D.R) lam' A.H _ _ hκ hDS'
    simp only [hκe] at this
    exact this
  obtain ⟨S0, hS0⟩ := hDS.2.2.2.2.2.1
  have hset : {S | IsKTypeOf (epsSH D.R) (fun g => A.σ (PS⁻¹ * g * PS)) (lowK (epsSH D.R) lam') S} = {S0} := by
    ext S
    constructor
    · intro h; exact hM1 hH τ lam' hl hHC A.H _ hDS S S0 h hS0
    · intro h; rw [Set.mem_singleton_iff.1 h]; exact hS0
  have hv0S : A.v0 ∈ S0 := by
    have h := hv0low
    unfold lowKSub at h
    rw [hset, sSup_singleton] at h
    exact h
  obtain ⟨hfd, hst, hirr, ⟨w0, hw0S, hw0ne, hwt⟩, -⟩ := id hS0
  have := hfd
  have hsm : ∀ u ∈ S0, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u :=
    fun u hu => hSm _ _ (epsSH D.R) lam' A.H A.σ hHC hDSH u ⟨S0, hfd, hu, kstable_Hpk hPS hst⟩
  have hS0ne : S0 ≠ ⊥ := by
    intro hb; rw [hb] at hw0S; exact hw0ne (by simpa using hw0S)

  set m : ℝ := A.cN * (Module.finrank ℂ W.Wp : ℝ) with hm
  have hm0 : 0 < m := mul_pos hcN (by exact_mod_cast Module.finrank_pos)
  set a : ℝ := ‖A.v0‖ / Real.sqrt m with ha
  have hαsq : ((‖(a : ℂ)‖₊ : ℝ≥0∞)) ^ 2 = ((‖A.v0‖₊ : ℝ≥0∞)) ^ 2 * (ENNReal.ofReal m)⁻¹ := by
    rw [← Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq, ← Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq, ← ENNReal.ofReal_inv_of_pos hm0,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ha, div_pow, Real.sq_sqrt hm0.le, div_eq_mul_inv]
  have hM0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
  have hMt : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hαt : ((‖(a : ℂ)‖₊ : ℝ≥0∞)) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hN' := hN
  rw [hN'] at hS hq

  have tw : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u → ∀ Φ0 : (Fin (D.R.rS + 1) → ℝ) → ℝ≥0∞, Measurable Φ0 →
      ∫⁻ x, Φ0 (fun i => lA D.R.k D.R.rS W.z (Matrix.of x) i) *
          (‖(a : ℂ) • A.B (A.σ (twT D.R.k D.R.rS) (A.σ (Matrix.of x) u))‖₊ : ℝ≥0∞) ^ 2 ∂W.νS =
        ((‖(a : ℂ)‖₊ : ℝ≥0∞)) ^ 2 *
          ∫⁻ x, Φ0 (fun i => lA D.R.k D.R.rS W.z (Matrix.of x) i) * (‖A.B (A.σ (Matrix.of x) u)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS := by
    intro u hu Φ0 hΦ0
    rw [← twist_lintegral hLN hσ hz hTpos c1 hπiso hB1 (kapN D θ) hG hUW hS hq hu hΦ0, ← lintegral_const_mul' _ _ hαt]
    refine lintegral_congr fun x => ?_
    rw [nnnorm_smul, ENNReal.coe_mul, mul_pow]
    ring
  refine ⟨fun v => (a : ℂ) • A.B (A.σ (twT D.R.k D.R.rS) v), PS, w0, ?_, ?_, hPS, ?_, hw0ne, ?_⟩
  · rw [← scale_turn D]
    exact bessel_smul (bessel_twist A.σ hone hmul hiso hz hB1) _
  · intro v hv
    have h1 := tw v hv (fun _ => 1) measurable_const
    simp only [one_mul] at h1
    unfold l2SG
    rw [h1]
    have h2 := hBS hH τ w w' θ W hW lam' hl A hA hT v hv
    unfold l2SG at h2 hl2
    rw [hl2] at h2
    beta_reduce at h2
    rw [hαsq]
    calc (‖A.v0‖₊ : ℝ≥0∞) ^ 2 * (ENNReal.ofReal m)⁻¹ *
          ∫⁻ x, (‖A.B (A.σ (Matrix.of x) v)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS
        = (ENNReal.ofReal m)⁻¹ * ((∫⁻ x, (‖A.B (A.σ (Matrix.of x) v)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS) *
            (‖A.v0‖₊ : ℝ≥0∞) ^ 2) := by ring
      _ = (ENNReal.ofReal m)⁻¹ * (ENNReal.ofReal m * (‖v‖₊ : ℝ≥0∞) ^ 2) := by rw [h2]
      _ = (‖v‖₊ : ℝ≥0∞) ^ 2 := ENNReal.inv_mul_cancel_left hM0 hMt
  · have hl0 : l1 (lowK (epsSH D.R) lam') (lowK (epsSH D.R) lam') ≤ ((0 : ℕ) : ℝ) := by simp [l1]
    exact Submodule.subset_span ⟨_, _, _, hS0, hw0S, hwt, hl0, hl0⟩
  · intro F hF
    obtain ⟨CF, hCF⟩ := kinv_form hQ laLeftS_proved laRightK_proved hPS hσ hz hTpos c1 hπiso hB1 hG
      (by rw [hN'] at *; exact hS) (by rw [hN'] at *; exact hq) S0 hS0ne hst hirr hsm hF
    have eL : ∫⁻ x, F (fun i => lA D.R.k D.R.rS W.z (Matrix.of x) i) * (‖A.Φ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS =
        ENNReal.ofReal (‖A.v0‖ ^ 2) * CF := hCF A.v0 hv0S
    rw [eL]
    unfold Emom
    have ew := tw w0 (hsm w0 hw0S) F hF
    have e2 : ∫⁻ x, (fun g => F (fun i => lA D.R.k D.R.rS W.z g i)) (Matrix.of x) *
        (‖(a : ℂ) • A.B (A.σ (twT D.R.k D.R.rS) (A.σ (Matrix.of x) w0))‖₊ : ℝ≥0∞) ^ 2 ∂W.νS =
        ((‖(a : ℂ)‖₊ : ℝ≥0∞)) ^ 2 * (ENNReal.ofReal (‖w0‖ ^ 2) * CF) := by
      rw [ew, hCF w0 hw0S]
    erw [e2]
    rw [hl2]
    have hw0p : ENNReal.ofReal (‖w0‖ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have key : ∀ (M Wn V CF : ℝ≥0∞), M ≠ 0 → M ≠ ⊤ → Wn ≠ 0 → Wn ≠ ⊤ →
        V * CF = M * (Wn⁻¹ * (V * M⁻¹ * (Wn * CF))) := by
      intro M Wn V CF h1 h2 h3 h4
      calc V * CF = (M * M⁻¹) * ((Wn⁻¹ * Wn) * (V * CF)) := by
            rw [ENNReal.mul_inv_cancel h1 h2, ENNReal.inv_mul_cancel h3 h4]; simp
        _ = M * (Wn⁻¹ * (V * M⁻¹ * (Wn * CF))) := by ring
    rw [hαsq, Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq]
    exact key _ _ _ _ hM0 hMt hw0p ENNReal.ofReal_ne_top
end Formalism.MainNotions.S.Pv.Mom
