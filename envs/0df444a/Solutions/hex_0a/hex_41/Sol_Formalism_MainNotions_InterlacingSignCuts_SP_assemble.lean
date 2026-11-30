-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.SP.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:42.984577+00:00
-- url     : https://prove2.me/submissions/de348018-6a1a-45fe-af08-19ccdab8ccfb

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_7b.hex_dd.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_model_asymp
import Theorems.hex_40.hex_b6.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_norm_e
import Theorems.hex_c6.hex_3d.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_int_e
import Theorems.hex_96.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_norm_Iph_le
import Theorems.hex_2b.hex_3b.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_ibp
import Theorems.hex_c3.hex_d1.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_supp_deriv
import Theorems.hex_cb.hex_84.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_cs_of_supp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
open MeasureTheory Complex Filter Set
open scoped ContDiff Real
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.SP
namespace Formalism.MainNotions.InterlacingSignCuts.SP
theorem _root_.solution (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x₀ σ μ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (S : Set ℝ) (hS : IsCompact S) (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (hpS : Function.support p ⊆ S)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : η 0 = 1)
    (hsub : ∀ l : ℝ, Iph φ l p = cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) *
      ∫ v : ℝ, cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v)
    (hstep : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → Function.support f ⊆ S → ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧
      Function.support c ⊆ S ∧ ∀ x, f x = (f x₀ / (√μ : ℝ)) * p x + ((deriv φ x : ℝ) : ℂ) * c x)
    (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (haS : Function.support a ⊆ S) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ‖Iph φ l a - cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) *
        (((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4))) * (a x₀ / (√μ : ℝ))‖ ≤ C / (l * √l) := by
  have hφc : Continuous φ := hφ.continuous
  have hφ'cc : Continuous fun x : ℝ => ((deriv φ x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hφ.continuous_deriv (by simp))
  have hpc : HasCompactSupport p := cs_of_supp hS p hpS

  have lin : ∀ (f c : ℝ → ℂ) (A : ℂ), ContDiff ℝ ∞ c → Function.support c ⊆ S →
      (∀ x, f x = A * p x + ((deriv φ x : ℝ) : ℂ) * c x) → ∀ l : ℝ, l ≠ 0 →
      Iph φ l f = A * Iph φ l p + (I / l) * Iph φ l (deriv c) := by
    intro f c A hc hcS hf l hl
    have hcc := cs_of_supp hS c hcS
    rw [← ibp φ hφ c hc hcc l hl]
    unfold Iph
    rw [← integral_const_mul, ← integral_add]
    · congr 1
      ext x
      rw [hf x]; ring
    · exact (int_e φ hφc l p hp.continuous hpc).const_mul A
    · exact int_e φ hφc l _ (hφ'cc.mul hc.continuous) hcc.mul_left
  obtain ⟨c₁, hc₁, hc₁S, h1⟩ := hstep a ha haS
  have hf₂ : ContDiff ℝ ∞ (deriv c₁) := (contDiff_infty_iff_deriv.1 hc₁).2
  obtain ⟨c₂, hc₂, hc₂S, h2⟩ := hstep (deriv c₁) hf₂ (supp_deriv hS.isClosed c₁ hc₁S)
  obtain ⟨C₀, hC₀, hmod⟩ := model_asymp η hη hηc σ hσ
  set A₁ : ℂ := a x₀ / (√μ : ℝ) with hA₁
  set A₂ : ℂ := deriv c₁ x₀ / (√μ : ℝ) with hA₂
  set N : ℝ := ∫ x, ‖deriv c₂ x‖ with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  refine ⟨‖A₁‖ * C₀ + ‖A₂‖ * (√(2 * π) + C₀) + N, fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith
  have hsl : 0 < √l := Real.sqrt_pos.2 hl0
  have hsl1 : 1 ≤ √l := Real.one_le_sqrt.2 hl
  have hsll : √l ≤ l := by
    calc √l = √l * 1 := (mul_one _).symm
      _ ≤ √l * √l := by gcongr
      _ = l := Real.mul_self_sqrt hl0.le
  set e₀ : ℂ := cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) with he₀
  set Md : ℂ := ∫ v : ℝ, cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v with hMd
  set B : ℂ := ((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4)) with hB
  have hm := hmod l hl
  rw [hη0, mul_one, ← hMd, ← hB] at hm
  have he₀n : ‖e₀‖ = 1 := norm_e l (φ x₀)
  have hBn : ‖B‖ = √(2 * π) / √l := by
    rw [hB, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : I * ((π : ℂ) * σ / 4) = ((π * σ / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one, Real.sqrt_div (by positivity)]
  have hMdn : ‖Md‖ ≤ (√(2 * π) + C₀) / √l := by
    calc ‖Md‖ = ‖(Md - B) + B‖ := by congr 1; ring
      _ ≤ ‖Md - B‖ + ‖B‖ := norm_add_le _ _
      _ ≤ C₀ / (l * √l) + √(2 * π) / √l := by rw [hBn]; gcongr
      _ ≤ C₀ / √l + √(2 * π) / √l := by
          gcongr
          calc √l = 1 * √l := (one_mul _).symm
            _ ≤ l * √l := by gcongr
      _ = _ := by ring
  have E1 := lin a c₁ A₁ hc₁ hc₁S h1 l hl0.ne'
  have E2 := lin (deriv c₁) c₂ A₂ hc₂ hc₂S h2 l hl0.ne'
  rw [hsub l, ← he₀, ← hMd] at E1 E2
  have hIl : ‖(I / (l : ℂ))‖ = 1 / l := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hl0.le]
  have key : Iph φ l a - e₀ * B * A₁ =
      A₁ * e₀ * (Md - B) + (I / l) * (A₂ * (e₀ * Md)) + (I / l) * ((I / l) * Iph φ l (deriv c₂)) := by
    rw [E1, E2]; ring
  rw [key]
  calc ‖A₁ * e₀ * (Md - B) + (I / l) * (A₂ * (e₀ * Md)) + (I / l) * ((I / l) * Iph φ l (deriv c₂))‖
      ≤ ‖A₁ * e₀ * (Md - B)‖ + ‖(I / l) * (A₂ * (e₀ * Md))‖ + ‖(I / l) * ((I / l) * Iph φ l (deriv c₂))‖ :=
        norm_add₃_le
    _ = ‖A₁‖ * ‖Md - B‖ + 1 / l * (‖A₂‖ * ‖Md‖) + 1 / l * (1 / l * ‖Iph φ l (deriv c₂)‖) := by
        simp only [norm_mul, he₀n, hIl, mul_one, one_mul]
    _ ≤ ‖A₁‖ * (C₀ / (l * √l)) + 1 / l * (‖A₂‖ * ((√(2 * π) + C₀) / √l)) + 1 / l * (1 / √l * N) := by
        gcongr
        exact norm_Iph_le φ l _
    _ = _ := by field_simp
end Formalism.MainNotions.InterlacingSignCuts.SP
