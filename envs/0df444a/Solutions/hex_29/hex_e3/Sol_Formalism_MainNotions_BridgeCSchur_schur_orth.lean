-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.schur_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:13:30.680906+00:00
-- url     : https://prove2.me/submissions/c9fb4fd2-6dd9-4c8d-8bae-4b36bbb92c5e

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_d2.hex_f7.Thm_Formalism_MainNotions_BridgeCSchur_schur_bounded
import Theorems.hex_31.hex_2e.Thm_Formalism_MainNotions_BridgeCSchur_Iint_inv
import Theorems.hex_72.hex_ba.Thm_Formalism_MainNotions_BridgeCSchur_Iint_integrable
import Theorems.hex_73.hex_6e.Thm_Formalism_MainNotions_BridgeCSchur_Aop_inner
import Theorems.hex_15.hex_2d.Thm_Formalism_MainNotions_BridgeCSchur_Aop_comm
import Theorems.hex_42.hex_ee.Thm_Formalism_MainNotions_BridgeCSchur_star_rho
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)}
variable [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure] [Nontrivial H] (h : SqRep μ ρ)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : H,
      Integrable (fun g => ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ g v'⟫_ℂ) μ ∧
      ∫ g, ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ g v'⟫_ℂ ∂μ = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ) := by
  have hscal : ∀ v v' : H, ∃ c : ℂ, Aop h v v' = c • (1 : H →L[ℂ] H) := by
    intro v v'
    refine schur_bounded (Set.range ρ) ?_ ?_ (Aop h v v') ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨a⁻¹, (star_rho h a).symm⟩
    · intro S hS hinv
      exact hirr S hS (fun g x hx => hinv (ρ g) ⟨g, rfl⟩ x hx)
    · rintro _ ⟨a, rfl⟩
      exact Aop_comm h v v' a
  choose c hc using hscal
  have hI : ∀ v w v' w' : H, Iint μ ρ v w v' w' = c v v' * ⟪w, w'⟫_ℂ := by
    intro v w v' w'
    rw [← Aop_inner h v v' w w', hc v v', ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_smul_right]
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have hn : (0 : ℝ) < ‖e‖ := norm_pos_iff.2 he
  have hc0 : Continuous fun g => ρ g e := h.cont e
  have hfc : Continuous fun g => ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 := by
    first
    | exact (continuous_const.inner hc0).norm.pow 2
    | fun_prop
  have hfi : Integrable (fun g => ‖⟪e, ρ g e⟫_ℂ‖ ^ 2) μ := by
    have hi := (Iint_integrable h e e e e).norm
    refine hi.congr (ae_of_all _ fun g => ?_)
    simp only [norm_mul, norm_star, sq]
  have hpos : 0 < ∫ g, ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun g => sq_nonneg _) hfi]
    refine hfc.isOpen_support.measure_pos μ ⟨1, ?_⟩
    simp only [Function.mem_support, h.one, ContinuousLinearMap.one_apply]
    first
    | exact pow_ne_zero 2 (norm_ne_zero_iff.2 (inner_self_ne_zero.2 he))
    | simpa using he
  have hIe : Iint μ ρ e e e e = ((∫ g, ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold Iint
    first
    | rw [← integral_ofReal]
    | rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    show ⟪e, ρ g e⟫_ℂ * star ⟪e, ρ g e⟫_ℂ = ((‖⟪e, ρ g e⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
    first
    | rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    | exact RCLike.mul_conj _
    | simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.star_def]
    | (rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_abs]; push_cast; ring)
  have hee : ⟪e, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    first
    | (rw [inner_self_eq_norm_sq_to_K]; norm_cast)
    | simp [inner_self_eq_norm_sq_to_K]
  have key : ∀ v v' : H, c v v' * ((‖e‖ ^ 2 : ℝ) : ℂ) = c e e * ⟪v', v⟫_ℂ := by
    intro v v'
    rw [← hee, ← hI v e v' e, Iint_inv h v e v' e, hI e v' e v]
  have hce : c e e * ((‖e‖ ^ 2 : ℝ) : ℂ) = ((∫ g, ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← hee, ← hI e e e e, hIe]
  have hn' : ((‖e‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_pos hn 2).ne'
  have hE : ((‖e‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hI0 : ((∫ g, ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  refine ⟨(‖e‖ ^ 2) ^ 2 / ∫ g, ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 ∂μ, div_pos (pow_pos (pow_pos hn 2) 2) hpos,
    fun v w v' w' => ⟨Iint_integrable h v w v' w', ?_⟩⟩
  show Iint μ ρ v w v' w' = _
  have hcv : c v v' = c e e * ⟪v', v⟫_ℂ / ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff hn', key v v']
  have hcee : c e e = ((∫ g, ‖⟪e, ρ g e⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) / ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff hn', hce]
  rw [hI v w v' w', hcv, hcee]
  push_cast
  first
  | (field_simp; ring)
  | field_simp
end Formalism.MainNotions.BridgeCSchur
