-- Prove2me | solution 1 for GlobalTheory.DSProj.integrable_eFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:47.031159+00:00
-- url     : https://prove2.me/submissions/747efc15-8a28-45e6-bd2e-26d042286c29

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExpStatement
import Definitions.hex_66.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjector
import Theorems.hex_11.hex_b3.Thm_GlobalTheory_DSProj_ofType_of_isHW
import Theorems.hex_e6.hex_ac.Thm_GlobalTheory_DSProj_pOf_herm
import Theorems.hex_9d.hex_a9.Thm_GlobalTheory_DSProj_pOf_mem
import Theorems.hex_45.hex_ea.Thm_GlobalTheory_DSProj_hsNorm_conj
import Theorems.hex_20.hex_e7.Thm_GlobalTheory_DSProj_norm_le_hsNorm
import Theorems.hex_98.hex_f4.Thm_GlobalTheory_DSProj_integrable_exp_neg_norm
import Theorems.hex_1e.hex_ba.Thm_GlobalTheory_DSProj_exponent_le
import Theorems.hex_33.hex_d8.Thm_GlobalTheory_DSProj_continuous_eFun
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_CoefProjector_continuous_eFun
import Theorems.hex_4c.hex_c5.Thm_GlobalTheory_T_polarJac_le_exp_hsNorm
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix MeasureTheory
open GlobalTheory GlobalTheory.DSProj
variable {p q : ℕ}
variable {T : GrpData p q}
namespace GlobalTheory.DSProj
theorem _root_.solution (X : ProvA) (h2 : DiscreteSeriesPositivity X) (h6 : CoverHaarIntegration X) (lam : Ix p q → ℚ) (hl : IsParam lam)
    (h : ℝ) (hg : GapGe lam h) (hh : rangeOfSeventhSum p q ≤ h) (v : (X.ds p q lam).HK.V)
    (hv : UnitHW (X.ds p q lam) (blattner lam) v) :
    Integrable (eFun (X.ds p q lam) v) (X.grp p q).haar := by
  have hc := continuous_eFun (X.ds p q lam) v
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  obtain ⟨⟨c, mK, -, hprob, hK, -, hint⟩, hinv, hdec, hJ⟩ := h6 p q
  obtain ⟨C, a, ha, hC⟩ := exponent_le hh
  have hiso : (X.ds p q lam).ι v ∈ isoVec (X.ds p q lam) (blattner lam) := ⟨v, ofType_of_isHW (X.ds p q lam) hv.1, rfl⟩
  have hd := (X.ds p q lam).fdeg_pos
  rw [hasFiniteIntegral_iff_enorm, hint _ hc.enorm.measurable]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  haveI : (volume : Measure (Fin q → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (Fin p → Fin q → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hI := ((integrable_exp_neg_norm (volume : Measure (Fin p → Fin q → ℂ)) ha).const_mul
    ((X.ds p q lam).fdeg * Real.exp C)).2
  rw [hasFiniteIntegral_iff_enorm] at hI
  refine lt_of_le_of_lt (lintegral_mono fun B => ?_) hI
  set Y := pOf (Matrix.of B) with hY
  have hYm : Y ∈ pR p q := pOf_mem _
  set E := Real.exp (-(h / 8) * min (hsNorm Y ^ 2) (hsNorm Y / Real.sqrt (2 * (min p q : ℕ)))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have b1 : ∫⁻ k, ‖eFun (X.ds p q lam) v (k * (X.grp p q).expt Y)‖ₑ ∂mK ≤ ENNReal.ofReal ((X.ds p q lam).fdeg * E) := by
    have hae : ∀ᵐ k ∂mK, k ∈ (X.grp p q).Kset := hK
    refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((X.ds p q lam).fdeg * E))
      (hae.mono fun k hk => ?_)) (by simp)
    have := (h2 p q lam hl h hg hh).2 k hk Y hYm _ hiso _ hiso
    rw [hv.2, mul_one, mul_one] at this
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [eFun, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left this hd.le
  have b2 : polJ Y ≤ Real.exp (((p + q : ℕ) : ℝ) * Real.sqrt (2 * (min p q : ℕ)) * hsNorm Y) := by
    obtain ⟨k, hk, t, ht⟩ := hdec Y hYm
    have e1 : hsNorm Y = hsNorm (aOf p q t) := hsNorm_conj (pOf_herm _) (pOf_herm _) _ ht
    have e2 : polJ Y = polJ (aOf p q t) := by
      rw [ht]; exact hinv k hk _ (pOf_mem _)
    rw [e1, e2, hJ]
    exact GlobalTheory.T.polarJac_le_exp_hsNorm p q t
  refine le_trans (mul_le_mul' b1 (ENNReal.ofReal_le_ofReal b2)) ?_
  rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc _ E, mul_assoc _ (Real.exp C), hE, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hd.le
  have := hC (Matrix.of B)
  have hb := mul_le_mul_of_nonneg_left (norm_le_hsNorm B) ha.le
  linarith
end GlobalTheory.DSProj
