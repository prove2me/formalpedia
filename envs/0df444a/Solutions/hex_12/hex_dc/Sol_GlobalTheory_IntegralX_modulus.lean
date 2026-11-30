-- Prove2me | solution 1 for GlobalTheory.IntegralX.modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:13.151413+00:00
-- url     : https://prove2.me/submissions/d5feac60-e820-4fc5-9a84-0ba573823e2e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_b2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaCharHalfPeriodEqZeroIffStatement
import Definitions.hex_6c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfPeriodWeierstrassValueMemConjStatement
import Definitions.hex_8e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPeriodElement
import Theorems.hex_65.hex_d1.Thm_GlobalTheory_IntegralX_cubic
import Theorems.hex_b9.hex_4b.Thm_GlobalTheory_IntegralX_scaling
import Theorems.hex_50.hex_2f.Thm_GlobalTheory_IntegralX_thetaChar_zero
import Theorems.hex_01.hex_ee.Thm_GlobalTheory_IntegralX_wp_shift
import Theorems.hex_b6.hex_00.Thm_GlobalTheory_IntegralX_alg
import Theorems.hex_8b.hex_8e.Thm_GlobalTheory_IntegralX_half_coords
import Theorems.hex_9c.hex_ee.Thm_GlobalTheory_IntegralX_discr_eta
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_76.Thm_GlobalTheory_T_thetaChar_half_period_eq_zero_iff_odd_add_odd_add
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
noncomputable section
open GlobalTheory GlobalTheory.IntegralX
namespace GlobalTheory.IntegralX
theorem _root_.solution (hL : PeriodLatticeAgreement.LatticePeriodEta) (hT : ThetaConstantWeber.ThetaWeberStatement)
    (Λ : AddSubgroup ℂ) (ω₁ : ℂ) (τ : UpperHalfPlane) (t : ℂ) (hω : ω₁ ≠ 0)
    (hΛ : JacobiThetaHalfCharacteristic.IsPeriodLattice Λ ω₁ (τ : ℂ)) (hd : discr Λ = 1) (h2 : 2 * t ∈ Λ) (ht : t ∉ Λ)
    (a b : Fin 2) (hab : JacobiThetaHalfCharacteristic.IsEvenChar a b) (hz : JacobiThetaHalfCharacteristic.thetaChar a b (t / ω₁) (τ : ℂ) = 0) :
    (12 * Formalism.MainNotions.StandardLatticesGL3.wpF Λ t ^ 2 - g2 Λ) / 4 ≠ 0 ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      1 / ((12 * Formalism.MainNotions.StandardLatticesGL3.wpF Λ t ^ 2 - g2 Λ) / 4) ^ 3 =
        s * (JacobiThetaHalfCharacteristic.thetaChar a b 0 (τ : ℂ) / ModularForm.eta (τ : ℂ)) ^ 12 := by
  obtain ⟨hdiff, hjac, -, -⟩ := hT τ
  obtain ⟨c1, c2, c3⟩ := cubic τ hdiff hjac
  obtain ⟨d1, d2, d3⟩ := hdiff
  obtain ⟨hg2, -, hwp⟩ := scaling Λ ω₁ τ hω hΛ
  obtain ⟨m, n, hmn⟩ := half_coords hω hΛ h2
  have hη : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  have hD := discr_eta hL hω hΛ hd
  have hpar := (GlobalTheory.T.thetaChar_half_period_eq_zero_iff_odd_add_odd_add τ hjac m n a b hab).1 (by rw [← hmn]; exact hz)
  rw [hg2, hwp t ht, hmn, thetaChar_zero]
  unfold ThetaConstantWeber.JacobiProduct at hjac
  have hY : ∀ e g : ℂ, (12 * (e / ω₁ ^ 2) ^ 2 - g / ω₁ ^ 4) / 4 = (12 * e ^ 2 - g) / 4 / ω₁ ^ 4 := by
    intro e g
    field_simp
  rw [hY]
  have key : ∀ (A B C Y σ : ℂ), (σ = 1 ∨ σ = -1) → A * B * C = 2 * ModularForm.eta (τ : ℂ) ^ 3 →
      Y = σ * ((Real.pi : ℂ) ^ 4 * A ^ 4 * B ^ 4) →
      Y / ω₁ ^ 4 ≠ 0 ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        1 / (Y / ω₁ ^ 4) ^ 3 = s * (C / ModularForm.eta (τ : ℂ)) ^ 12 := fun A B C Y σ hσ hABC hY' => by
    have h := alg hω hη hσ hABC hD (Y := Y / ω₁ ^ 4) (by rw [hY'])
    exact ⟨h.1, σ, hσ, h.2⟩
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hpar
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    unfold JacobiThetaHalfCharacteristic.IsEvenChar at hab
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  ·
    have hm : m = 2 * p + 1 := by simpa using hp
    have hn : n = 2 * q + 1 := by simpa using hq
    have e : ((m : ℂ) + (n : ℂ) * (τ : ℂ)) / 2 = (1 + (τ : ℂ)) / 2 + ((p : ℂ) + (q : ℂ) * (τ : ℂ)) := by
      rw [hm, hn]; push_cast; ring
    rw [e, wp_shift]
    refine key (ThetaConstantWeber.thetaConst 0 1 τ) (ThetaConstantWeber.thetaConst 1 0 τ) (ThetaConstantWeber.thetaConst 0 0 τ) _ (-1)
      (Or.inr rfl) (by linear_combination hjac) ?_
    rw [c3]
    linear_combination (-(ThetaConstantWeber.wp τ ((1 + (τ : ℂ)) / 2) - ThetaConstantWeber.wp τ ((τ : ℂ) / 2))) * d2 +
      (-(Real.pi : ℂ) ^ 2 * ThetaConstantWeber.thetaConst 0 1 τ ^ 4) * d3
  ·
    have hm : m = 2 * p := by simp at hp; omega
    have hn : n = 2 * q + 1 := by simpa using hq
    have e : ((m : ℂ) + (n : ℂ) * (τ : ℂ)) / 2 = (τ : ℂ) / 2 + ((p : ℂ) + (q : ℂ) * (τ : ℂ)) := by
      rw [hm, hn]; push_cast; ring
    rw [e, wp_shift]
    refine key (ThetaConstantWeber.thetaConst 0 0 τ) (ThetaConstantWeber.thetaConst 1 0 τ) (ThetaConstantWeber.thetaConst 0 1 τ) _ 1
      (Or.inl rfl) (by linear_combination hjac) ?_
    rw [c2]
    linear_combination (-(ThetaConstantWeber.wp τ ((τ : ℂ) / 2) - ThetaConstantWeber.wp τ ((1 + (τ : ℂ)) / 2))) * d1 +
      ((Real.pi : ℂ) ^ 2 * ThetaConstantWeber.thetaConst 0 0 τ ^ 4) * d3
  ·
    have hm : m = 2 * p + 1 := by simpa using hp
    have hn : n = 2 * q := by simp at hq; omega
    have e : ((m : ℂ) + (n : ℂ) * (τ : ℂ)) / 2 = 1 / 2 + ((p : ℂ) + (q : ℂ) * (τ : ℂ)) := by
      rw [hm, hn]; push_cast; ring
    rw [e, wp_shift]
    refine key (ThetaConstantWeber.thetaConst 0 0 τ) (ThetaConstantWeber.thetaConst 0 1 τ) (ThetaConstantWeber.thetaConst 1 0 τ) _ 1
      (Or.inl rfl) (by linear_combination hjac) ?_
    rw [c1]
    linear_combination (ThetaConstantWeber.wp τ (1 / 2) - ThetaConstantWeber.wp τ ((1 + (τ : ℂ)) / 2)) * d1 +
      ((Real.pi : ℂ) ^ 2 * ThetaConstantWeber.thetaConst 0 0 τ ^ 4) * d2
end GlobalTheory.IntegralX
