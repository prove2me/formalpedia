-- Prove2me | solution 1 for WlocSk.PtD.aBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:27:04.741122+00:00
-- url     : https://prove2.me/submissions/c2319e11-115d-4127-832e-d956d0c000bd

import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Definitions.hex_69.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_PsiGenNorm
import Theorems.hex_a7.hex_1f.Thm_WlocSk_PtD_bInt_bound
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
import Theorems.hex_51.hex_d2.Thm_WlocSk_PtD_gr_one
import Theorems.hex_fc.hex_86.Thm_WlocSk_PtD_opn_continuous
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg
import Theorems.hex_fa.hex_48.Thm_WlocSk_PtD_ptDecay_of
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


section
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
section Bound
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  {σ : Mat k r → (H →L[ℂ] H)} {π : Mat k r → (Vp →L[ℂ] Vp)}
end Bound
private theorem measurable_ofReal_opn_rpow_snd : Measurable fun p : Mt k r × Mt k r => ENNReal.ofReal (opn (of p.2) ^ (-(N1H k r))) := by
  have hc : Continuous fun m : Mt k r => opn (of m) := (opn_continuous (k := k) (r := r)).comp continuous_id
  exact ENNReal.measurable_ofReal.comp ((hc.measurable.pow_const _).comp measurable_snd)
end WlocSk.PtD
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
namespace WlocSk.PtD
theorem _root_.solution (hSG : SigmaG) (hD : Decay) (hRG : ReprodG) (hS : SGrp) (hPi : PiUnit)
    (hNI : NIntDecay) (hU : UWComp) : ABound := by
  intro k r z c u v b H _ _ _ σ Vp _ _ _ π w μG μS ν μW μN hyp hRD hCW x₀ hx₀ ξ
  obtain ⟨hset, hDS, hHCW, hLow, hGh, hSh, hQ, hWh, hNh, hWfin, hNfin⟩ := hyp
  have hinWb : inWb k r z := hset.2.2.1
  have hTz : 0 < Tz k r z := hset.2.2.2.1
  have hσ : IsURepOn (Gr k r) σ := hSG k r _ _ H σ hDS
  obtain ⟨hUWG, hNG, hUWgrp, _, _⟩ := hS k r z c hinWb hTz
  have hπu := (hPi k r z u Vp π hinWb hTz hHCW).2
  obtain ⟨Cφ, _, hCφ⟩ := ptDecay_of hSG hD hRG k r z c u v b H σ Vp π w μG μS ν μW μN
    ⟨hset, hDS, hHCW, hLow, hGh, hSh, hQ, hWh, hNh, hWfin, hNfin⟩ hRD hCW x₀ hx₀
  obtain ⟨K0, hK0⟩ := (hU k r z hinWb hTz).exists_bound_of_continuousOn
    (opn_continuous (k := k) (r := r)).continuousOn
  set Kw := max K0 0
  have hKw0 : 0 ≤ Kw := le_max_right _ _
  have hKw : ∀ h ∈ UWset k r z, opn h⁻¹ ≤ Kw := by
    intro h hh
    have hinv : h⁻¹ ∈ UWset k r z := ((hUWgrp h hh h hh).2.1)
    have := hK0 _ hinv
    rw [Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) (le_trans this (le_max_left _ _))
  set N := N1H k r
  haveI : SigmaFinite μN := hNh.1
  haveI : SigmaFinite μW := hWh.1
  set I := ∫⁻ m : Mt k r, ENNReal.ofReal (opn (of m) ^ (-N)) ∂μN
  have hI : I < ∞ := hNI k r μN hNh hNfin
  set A := Cφ * (Kw * (opn (Hpk k r) * opn (Hpk k r))) ^ N * ‖ξ‖
  have hCφ0 : 0 ≤ Cφ := le_trans (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (opn_nonneg _) _))
    (hCφ 1 gr_one)
  have hH0 : 0 ≤ opn (Hpk k r) * opn (Hpk k r) := mul_nonneg (opn_nonneg _) (opn_nonneg _)
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hCφ0 (Real.rpow_nonneg (mul_nonneg hKw0 hH0) _)) (norm_nonneg _)
  refine ⟨A * I.toReal * (μW Set.univ).toReal,
    mul_nonneg (mul_nonneg hA0 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg, ?_⟩
  intro g hg
  have hW_ae : ∀ᵐ x ∂μW, of x ∈ UWset k r z := ae_iff.mpr (by simpa using hWh.2.2.1)
  have hN_ae : ∀ᵐ x ∂μN, of x ∈ Nset k r := ae_iff.mpr (by simpa using hNh.2.2.1)
  have hae : ∀ᵐ p ∂(μW.prod μN), of p.1 ∈ UWset k r z ∧ of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hW_ae).and (Measure.quasiMeasurePreserving_snd.ae hN_ae)
  have hg0 : 0 ≤ opn g := opn_nonneg g
  have hpt : ∀ p : Mt k r × Mt k r, of p.1 ∈ UWset k r z → of p.2 ∈ Nset k r →
      ‖bInt z c σ π (σ x₀ w) ξ (σ g w) p‖ ≤ (A * opn g ^ N) * opn (of p.2) ^ (-N) := by
    intro p h1 h2
    have hinv1 : (of p.1)⁻¹ ∈ UWset k r z := (hUWgrp _ h1 _ h1).2.1
    have hb := bInt_bound z c hσ (w := w) (w' := σ x₀ w) (fun y hy => hCφ y hy) hKw0 ξ p (hUWG h1)
      (hKw _ h1) (hπu _ hinv1 ξ) (hNG h2) hg
    have heq : (Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g)) ^ N
        = (Kw * (opn (Hpk k r) * opn (Hpk k r))) ^ N * opn g ^ N := by
      rw [← Real.mul_rpow (mul_nonneg hKw0 hH0) hg0]
      ring_nf
    rw [heq] at hb
    calc _ ≤ _ := hb
      _ = (A * opn g ^ N) * opn (of p.2) ^ (-N) := by simp only [A]; ring
  have hmeas : Measurable fun p : Mt k r × Mt k r => ENNReal.ofReal (opn (of p.2) ^ (-N)) :=
    measurable_ofReal_opn_rpow_snd
  calc ∫⁻ p, ‖bInt z c σ π (σ x₀ w) ξ (σ g w) p‖ₑ ∂(μW.prod μN)
      ≤ ∫⁻ p, ENNReal.ofReal (A * opn g ^ N) * ENNReal.ofReal (opn (of p.2) ^ (-N)) ∂(μW.prod μN) := by
        apply lintegral_mono_ae
        filter_upwards [hae] with p hp
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hg0 _))]
        exact ENNReal.ofReal_le_ofReal (hpt p hp.1 hp.2)
    _ = ENNReal.ofReal (A * opn g ^ N) * (μW Set.univ * I) := by
        rw [lintegral_const_mul _ hmeas, lintegral_prod _ hmeas.aemeasurable]
        simp only [lintegral_const]
        ring
    _ = ENNReal.ofReal (A * I.toReal * (μW Set.univ).toReal * opn g ^ N) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA0 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (mul_nonneg hA0 ENNReal.toReal_nonneg), ENNReal.ofReal_mul hA0,
          ENNReal.ofReal_mul hA0, ENNReal.ofReal_toReal hI.ne,
          ENNReal.ofReal_toReal (measure_ne_top μW Set.univ)]
        ring
    _ ≤ _ := le_rfl
end WlocSk.PtD
