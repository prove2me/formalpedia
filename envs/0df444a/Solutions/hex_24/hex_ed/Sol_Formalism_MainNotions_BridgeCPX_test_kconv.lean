-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.test_kconv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:04.262295+00:00
-- url     : https://prove2.me/submissions/66f43591-15ae-4458-805b-2d05a9e66e2f

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_82.hex_2d.Thm_Formalism_MainNotions_BridgeCPX_contDiff_param_integral
import Theorems.hex_ec.hex_45.Thm_Formalism_MainNotions_BridgeCPX_ContDiff_mmul
import Theorems.hex_d9.hex_53.Thm_Formalism_MainNotions_BridgeCPX_closedEmb_toMK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_40.hex_6e.Thm_Formalism_REAL_indefinite_unitary_inv_closed
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] msM
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_631
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_632
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_634
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {e : KG ε → ℂ} (he : Continuous e) {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) :
    IsTest (kconv ε e Φ) := by
  have hK : IsCompact (Kset ε) := (maximal_compact_facts n ε).2.1
  constructor
  · obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ Kset ε ⊆ Metric.closedBall 0 R := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
    let χ : ContDiffBump (0 : Matrix (Fin n) (Fin n) ℂ) := ⟨R, R + 1, hR0, by linarith⟩
    let Ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ := fun p y => (χ y : ℂ) * Φ (sharpL ε y * p)
    have hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ) := by
      apply ContDiff.mul
      · exact Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_snd)
      · exact hΦ.1.comp (ContDiff.mmul ((sharpL ε).contDiff.comp contDiff_snd) contDiff_fst)
    let f : Matrix (Fin n) (Fin n) ℂ → ℂ := Function.extend (fun k : KG ε => toMK k) e 0
    have hinj : Function.Injective (fun k : KG ε => toMK k) := closedEmb_toMK.injective
    have hf : LocallyIntegrable f ((muK ε).map (fun k : KG ε => toMK k)) := by
      rw [locallyIntegrable_iff]
      intro k hk
      rw [closedEmb_toMK.measurableEmbedding.integrableOn_map_iff]
      have : f ∘ (fun k : KG ε => toMK k) = e := by
        funext k
        exact hinj.extend_apply e 0 k
      rw [this]
      exact he.continuousOn.integrableOn_compact (closedEmb_toMK.isCompact_preimage hk)
    have key := contDiff_param_integral (hB := (⟨rfl⟩ : @BorelSpace _ _ (msM n))) hf (Ψ := Ψ) (k := tsupport χ)
      χ.hasCompactSupport.isCompact
      (fun p x hx => by
        have : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [Ψ, this]) hΨ
    have e1 : kconv ε e Φ = fun p => ∫ y, Ψ p y • f y ∂((muK ε).map (fun k : KG ε => toMK k)) := by
      funext p
      rw [closedEmb_toMK.integral_map]
      unfold kconv
      congr 1
      funext k
      have h1 : χ (toMK k) = 1 := χ.one_of_mem_closedBall (hR k.2)
      have h2 : f (toMK k) = e k := hinj.extend_apply e 0 k
      show _ = ((χ (toMK k) : ℂ) * Φ (sharpL ε (toMK k) * p)) • f (toMK k)
      rw [h1, h2]
      simp [mul_comm]
    rw [e1]
    exact key
  · apply HasCompactSupport.intro
      ((hK.prod hΦ.2.isCompact).image (continuous_fst.matrix_mul continuous_snd))
    intro m hm
    unfold kconv
    have : ∀ k : KG ε, e k * Φ (sharpL ε (toMK k) * m) = 0 := by
      intro k
      by_contra hne
      apply hm
      have hne' : Φ (sharpL ε (toMK k) * m) ≠ 0 := fun h => hne (by rw [h, mul_zero])
      refine ⟨(toMK k, sharpL ε (toMK k) * m), ⟨k.2, subset_tsupport _ hne'⟩, ?_⟩
      show toMK k * (sharpL ε (toMK k) * m) = m
      rw [← Matrix.mul_assoc]
      have := (indefinite_unitary_inv_closed n ε (toMK k) (umat_mem (k : UJ ε))).1
      rw [sharpL_apply, this, Matrix.one_mul]
    simp_rw [this]
    simp
end Formalism.MainNotions.BridgeCPX
