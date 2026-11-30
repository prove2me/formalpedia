-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Pv_AmpDDPf_amp_core__bc5ddc4cbf6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T17:01:54.66854+00:00
-- url     : https://prove2.me/submissions/c3adc808-8af0-43f1-96ee-2b98997045f8

import Definitions.hex_67.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_ProductFirstParts
import Definitions.hex_ad.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_FlipOneTwo
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_ca.hex_d0.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_PsiM_eq
import Theorems.hex_d8.hex_76.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_inPair_nu
import Theorems.hex_2e.hex_b4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_inPair_pair
import Theorems.hex_e8.hex_65.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_mem_haarLieN
import Theorems.hex_e8.hex_fd.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_mem_sk
import Theorems.hex_64.hex_eb.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_uh_nuR
import Theorems.hex_fd.hex_5d.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_int_cell
import Theorems.hex_a7.hex_5e.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_lint_G_bound
import Theorems.hex_d8.hex_27.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_lint_cell
import Theorems.hex_bd.hex_2c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_map_inv_haarLieN
import Theorems.hex_12.hex_a5.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_measurable_mStab
import Theorems.hex_4e.hex_3c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_mp_inv_W_sk
import Theorems.hex_83.hex_4e.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_pairMeas_eq_map
import Theorems.hex_38.hex_d8.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_pair_split
import Theorems.hex_a6.hex_2e.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_schur_step
import Theorems.hex_89.hex_f2.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sigmaFinite_nu
import Theorems.hex_67.hex_61.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sigmaFinite_nuR
import Theorems.hex_7d.hex_e0.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sm_PsiM
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_2c.hex_10.Thm_P2M_PI_MirrorSection__uh_mul_4992d70a4799
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul
import Theorems.hex_e0.hex_f9.Thm_PI_WBL_Eventually_mono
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (L : LocBessel k r) {μG : Measure (Mt k r)} (hμG : IsHaarOn (UH (Hpk k r)) μG) {d : ℝ}
    (hd : 0 < d)
    (hSch : ∀ v w v' w' : L.Hs,
      Integrable (fun x : Mt k r => ⟪w, L.σ (Matrix.of x) v⟫_ℂ * star ⟪w', L.σ (Matrix.of x) v'⟫_ℂ) μG ∧
      ∫ x, ⟪w, L.σ (Matrix.of x) v⟫_ℂ * star ⟪w', L.σ (Matrix.of x) v'⟫_ℂ ∂μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ))
    (hNI : Formalism.FourierDecayAlt.ThreeDimData.NormInv) {w0 : L.Hs} (hw1 : ⟪w0, w0⟫_ℂ = 1) (l : L.Hs → L.Wp) (l' : L.Hs → L.Wq)
    {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hγ : γ ∈ UH (Hpk k r)) (hrel : IsRelStab L γ)
    {μR νR : Measure (Mt k r)} {ν : Measure (PairSp k r)} (hμR : IsHaarOn (RStab k r γ) μR)
    (hOQ : IsOrbQuot L γ μR ν)
    (hQ : PI.BesselPeriodGGP.IsQuotMeas μG (μR.map (fun x => fun i j => (γ⁻¹ * Matrix.of x * γ) i j)) νR)
    (hinv : MeasurePreserving (Formalism.FourierDecayAlt.P.B7.invM (k := k) (r := r)) μR μR)
    {a b C1 C2 : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hIG : Integrable (fun x : Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (b - a)) μG)
    (hpm : Integrable (Formalism.MainNotions.S.Pv.AmpDD.pairMaj γ b) ν)
    {v v' : L.Hs}
    (hbe1 : ∀ t ∈ UH (Hpk k r), Formalism.FourierDecayAlt.ThreeDimData.be L.z L.c L.π L.σ L.μW L.μN (L.σ t w0) v =
      (innerSL ℂ (l v)).smulRight (l (L.σ t w0)))
    (hbe2 : ∀ t ∈ UH (Hpk k r), Formalism.FourierDecayAlt.ThreeDimData.be L.z' L.c L.π' L.σ L.μW' L.μN (L.σ t w0) v' =
      (innerSL ℂ (l' v')).smulRight (l' (L.σ t w0)))
    (hC1 : ∀ g ∈ UH (Hpk k r), ‖⟪v, L.σ g w0⟫_ℂ‖ ≤ C1 * Formalism.FourierDecayAlt.B.gN g ^ (-a))
    (hC2 : ∀ g ∈ UH (Hpk k r), ‖⟪v', L.σ g w0⟫_ℂ‖ ≤ C2 * Formalism.FourierDecayAlt.B.gN g ^ (-a))
    (ξ : L.Wp) (ξ' : L.Wq) :
    (⟪l v, ξ⟫_ℂ * ⟪ξ', l' v'⟫_ℂ) • ampJ νR 1 (fun g => l (L.σ g w0)) (fun g => l' (L.σ g w0)) γ =
      ((d : ℂ)⁻¹) • OrbInt L (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') γ ν := by
  have hσR : SigmaFinite μR := hμR.1
  have hσνR : SigmaFinite νR := sigmaFinite_nuR hμG hμR hQ
  have hσν : SigmaFinite ν := sigmaFinite_nu L hγ hμR hOQ hNI hpm
  have hσW : SigmaFinite L.μW := L.hμW.1.1
  have hσW' : SigmaFinite L.μW' := L.hμW'.1.1
  have hWi := mp_inv_W_sk L.hz.1 L.hz.2 L.hμW.1
  have hWi' := mp_inv_W_sk L.hz'.1 L.hz'.2 L.hμW'.1
  have hNi : MeasurePreserving Formalism.FourierDecayAlt.P.B7.invM L.μN L.μN :=
    ⟨hinv.measurable, map_inv_haarLieN L.κN⟩
  have hWae : ∀ᵐ x ∂L.μW, Matrix.of x ∈ UWset k r L.z := ae_mem_sk L.hμW.1
  have hWae' : ∀ᵐ x ∂L.μW', Matrix.of x ∈ UWset k r L.z' := ae_mem_sk L.hμW'.1
  have hNae : ∀ᵐ x ∂L.μN, Matrix.of x ∈ Nset k r := ae_mem_haarLieN L.κN
  have hsm : StronglyMeasurable (fun q : (PairSp k r × Mt k r) × Mt k r =>
      PsiM L w0 v v' ξ ξ' γ (mStab γ q.1, q.2)) :=
    (sm_PsiM L w0 v v' ξ ξ' γ).comp_measurable
      (((measurable_mStab γ).comp measurable_fst).prodMk measurable_snd)
  have hF : Integrable (fun q : (PairSp k r × Mt k r) × Mt k r =>
      PsiM L w0 v v' ξ ξ' γ (mStab γ q.1, q.2)) ((ν.prod μR).prod νR) := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    have hmeas : Measurable (fun q : (PairSp k r × Mt k r) × Mt k r =>
        ‖PsiM L w0 v v' ξ ξ' γ (mStab γ q.1, q.2)‖ₑ) := hsm.measurable.enorm
    have hmeas2 : Measurable (fun pa : PairSp k r × Mt k r =>
        ∫⁻ x, ‖PsiM L w0 v v' ξ ξ' γ (mStab γ pa, x)‖ₑ ∂νR) :=
      hmeas.lintegral_prod_right'
    show ∫⁻ q, ‖PsiM L w0 v v' ξ ξ' γ (mStab γ q.1, q.2)‖ₑ ∂((ν.prod μR).prod νR) < ⊤
    calc ∫⁻ q, ‖PsiM L w0 v v' ξ ξ' γ (mStab γ q.1, q.2)‖ₑ ∂((ν.prod μR).prod νR)
        = ∫⁻ pa, ∫⁻ x, ‖PsiM L w0 v v' ξ ξ' γ (mStab γ pa, x)‖ₑ ∂νR ∂(ν.prod μR) :=
          lintegral_prod _ hmeas.aemeasurable
      _ = ∫⁻ p, ∫⁻ a, ∫⁻ x, ‖PsiM L w0 v v' ξ ξ' γ (mStab γ (p, a), x)‖ₑ ∂νR ∂μR ∂ν :=
          lintegral_prod _ hmeas2.aemeasurable
      _ = ∫⁻ p, ∫⁻ y, ‖Psi L w0 v v' ξ ξ' γ p y‖ₑ ∂μG ∂ν := by
          refine lintegral_congr_ae ((ae_inPair_nu L hμR hOQ).mono fun p hp => ?_)
          exact lint_cell L w0 v v' ξ ξ' hγ hrel hμG hμR hinv hQ hp
      _ ≤ ∫⁻ p, ENNReal.ofReal ((‖ξ‖ * ‖ξ'‖ * (|C1| * |C2|) *
            ∫ x, Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (b - a) ∂μG) *
              Formalism.MainNotions.S.Pv.AmpDD.pairMaj γ b p) ∂ν := by
          refine lintegral_mono_ae ((ae_inPair_nu L hμR hOQ).mono fun p hp => ?_)
          exact lint_G_bound L hμG hNI hb hab hIG w0 v v' ξ ξ' hC1 hC2 hγ hp
      _ < ⊤ := (hpm.const_mul _).lintegral_lt_top
  have hmap := pairMeas_eq_map L hμR hOQ
  have hL : ∀ᵐ x ∂νR, (⟪l v, ξ⟫_ℂ * ⟪ξ', l' v'⟫_ℂ) •
      (innerSL ℂ (l' (L.σ (Matrix.of x) w0))).smulRight (l (L.σ (γ * Matrix.of x) w0)) =
      ∫ pa, PsiM L w0 v v' ξ ξ' γ (mStab γ pa, x) ∂(ν.prod μR) := by
    filter_upwards [ae_uh_nuR hγ hμG hμR hQ, hF.prod_left_ae] with x hx hix
    have hgx : γ * Matrix.of x ∈ UH (Hpk k r) := WeylGroupFacts.uh_mul hγ hx
    have hsmx : StronglyMeasurable (fun q : PairSp k r => PsiM L w0 v v' ξ ξ' γ (q, x)) :=
      (sm_PsiM L w0 v v' ξ ξ' γ).comp_measurable (measurable_id.prodMk measurable_const)
    have hPM : (fun q => Psi L w0 v v' ξ ξ' γ q x) =ᵐ[pairMeas L]
        (fun q => PsiM L w0 v v' ξ ξ' γ (q, x)) :=
      (ae_inPair_pair L).mono fun q hq => (PsiM_eq L w0 v v' ξ ξ' hγ hq hx).symm
    have hintM : Integrable (fun q : PairSp k r => PsiM L w0 v v' ξ ξ' γ (q, x)) (pairMeas L) := by
      rw [hmap]
      exact (integrable_map_measure hsmx.aestronglyMeasurable (measurable_mStab γ).aemeasurable).2 hix
    rw [← pair_split L hWi hWi' hNi hWae hWae' hNae w0 v v' ξ ξ' l l' hx hgx (hbe1 _ hgx)
      (hbe2 _ hx) (hintM.congr hPM.symm), integral_congr_ae hPM, hmap,
      integral_map (measurable_mStab γ).aemeasurable hsmx.aestronglyMeasurable]
  have hsch : ∀ᵐ p ∂ν, ∫ a, ∫ x, PsiM L w0 v v' ξ ξ' γ (mStab γ (p, a), x) ∂νR ∂μR =
      ((d : ℂ)⁻¹) • besselIntg L (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') γ p := by
    filter_upwards [ae_inPair_nu L hμR hOQ] with p hp
    have hs := schur_step L hμG hd hSch hw1 v v' ξ ξ' hγ hp
    rw [int_cell L w0 v v' ξ ξ' hγ hrel hμG hμR hinv hQ hp hs.1, hs.2]
  calc (⟪l v, ξ⟫_ℂ * ⟪ξ', l' v'⟫_ℂ) •
        ampJ νR 1 (fun g => l (L.σ g w0)) (fun g => l' (L.σ g w0)) γ
      = ∫ x, (⟪l v, ξ⟫_ℂ * ⟪ξ', l' v'⟫_ℂ) •
          (innerSL ℂ (l' (L.σ (Matrix.of x) w0))).smulRight (l (L.σ (γ * Matrix.of x) w0)) ∂νR := by
        rw [integral_smul]
        simp [ampJ]
    _ = ∫ x, ∫ pa, PsiM L w0 v v' ξ ξ' γ (mStab γ pa, x) ∂(ν.prod μR) ∂νR := integral_congr_ae hL
    _ = ∫ pa, ∫ x, PsiM L w0 v v' ξ ξ' γ (mStab γ pa, x) ∂νR ∂(ν.prod μR) :=
        (integral_integral_swap (f := fun pa x => PsiM L w0 v v' ξ ξ' γ (mStab γ pa, x)) hF).symm
    _ = ∫ p, ∫ a, ∫ x, PsiM L w0 v v' ξ ξ' γ (mStab γ (p, a), x) ∂νR ∂μR ∂ν :=
        integral_prod _ hF.integral_prod_left
    _ = ∫ p, ((d : ℂ)⁻¹) • besselIntg L (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') γ p ∂ν :=
        integral_congr_ae hsch
    _ = ((d : ℂ)⁻¹) • OrbInt L (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') γ ν := by
        rw [integral_smul]
        rfl
end Formalism.MainNotions.S.Pv.AmpDDPf
