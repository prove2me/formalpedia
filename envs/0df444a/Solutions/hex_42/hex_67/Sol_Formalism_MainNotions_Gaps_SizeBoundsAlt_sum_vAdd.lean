-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.sum_vAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:00:42.653128+00:00
-- url     : https://prove2.me/submissions/775e786d-7955-4583-af6b-beab9e3c2862

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_07.hex_d9.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_log_norm_eq_neg_valuation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (a : K) (ha : a ≠ 0) :
    (Function.support fun la : HeightOneSpectrum (𝓞 K) => (vAdd la a : ℝ) * lnN la).Finite ∧
    ∑ᶠ la : HeightOneSpectrum (𝓞 K), (vAdd la a : ℝ) * lnN la = ∑ σ : K →+* ℂ, Real.log ‖σ a‖ := by
  classical
  have hpos : ∀ la : HeightOneSpectrum (𝓞 K), 0 < ‖NumberField.FinitePlace.embedding la a‖ := fun la =>
    norm_pos_iff.2 ((map_ne_zero _).2 ha)
  have hfin : (Function.mulSupport fun la : HeightOneSpectrum (𝓞 K) =>
      ‖NumberField.FinitePlace.embedding la a‖).Finite := by
    have h := NumberField.FinitePlace.hasFiniteMulSupport (K := K) ha
    have h2 : (Function.mulSupport fun w : NumberField.FinitePlace K => w a).Finite := h
    refine (h2.image NumberField.FinitePlace.equivHeightOneSpectrum).subset ?_
    intro la hla
    refine ⟨NumberField.FinitePlace.equivHeightOneSpectrum.symm la, ?_, by simp⟩
    simpa [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply] using hla
  constructor
  · refine hfin.subset ?_
    intro la hla
    rw [Function.mem_support] at hla
    rw [Function.mem_mulSupport]
    intro h1
    apply hla
    have := log_norm_eq_neg_valuation la ha
    rw [h1, Real.log_one] at this
    linarith
  · have hprod := NumberField.FinitePlace.prod_eq_inv_abs_norm (K := K) ha
    rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm] at hprod
    simp only [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply] at hprod
    have hlog := congrArg Real.log hprod
    rw [Real.log_finprod hpos, Rat.cast_inv, Rat.cast_abs, Real.log_inv] at hlog
    have h3 : ∑ᶠ la : HeightOneSpectrum (𝓞 K), (vAdd la a : ℝ) * lnN la =
        -∑ᶠ la : HeightOneSpectrum (𝓞 K), Real.log ‖NumberField.FinitePlace.embedding la a‖ := by
      rw [← finsum_neg_distrib]
      exact finsum_congr fun la => by rw [log_norm_eq_neg_valuation la ha]; ring
    rw [h3, hlog, neg_neg]
    rw [← Real.log_prod (fun σ _ => by simpa using ha)]
    congr 1
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f a‖)
      (fun φ => ‖φ a‖) (fun _ => by simp [RingHom.equivRatAlgHom_apply]), ← norm_prod,
      ← Algebra.norm_eq_prod_embeddings ℚ ℂ a]
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
