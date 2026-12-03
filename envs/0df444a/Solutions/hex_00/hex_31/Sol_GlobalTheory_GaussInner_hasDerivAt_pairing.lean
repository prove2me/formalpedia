-- Prove2me | solution 1 for GlobalTheory.GaussInner.hasDerivAt_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:34.572766+00:00
-- url     : https://prove2.me/submissions/c8a75ef0-5804-4a18-8fa5-520e9c647d31

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
import Theorems.hex_c6.hex_38.Thm_GlobalTheory_GaussInner_pr_apply
import Theorems.hex_76.hex_3e.Thm_GlobalTheory_GaussInner_pr_mulX
import Theorems.hex_31.hex_fa.Thm_GlobalTheory_GaussInner_IsPDer_coeff_X_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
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
attribute [local simp] GlobalTheory.FockSeq.diag_apply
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
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
variable [Fintype σ]
namespace GlobalTheory.GaussInner
theorem _root_.solution (E E' : dil σ) (D D' : σ → dil σ)
    (h : ∀ l, IsPDer l E.1 (D l).1) (h' : ∀ l, IsPDer l E'.1 (D' l).1) :
    HasDerivAt (fun s : ℝ => ∑' α, term s E.1 E'.1 α) (∑ l, pr ht (D l) (D' l)) t := by
  have hterm : ∀ s α, ∑ l, term s (mulX l (D l)).1 E'.1 α = (α.degree : ℂ) * term s E.1 E'.1 α := fun s α => by
    simp only [term, coe_mulX, (h _).coeff_X_mul, Finsupp.degree_eq_sum]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨r, htr, hr1⟩ := exists_between ht.2
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.trans htr, hr1⟩
  have hsum : Summable fun α : σ →₀ ℕ => r⁻¹ * ‖(α.degree : ℂ) * term r E.1 E'.1 α‖ := by
    refine Summable.mul_left _ ?_
    simp only [← hterm]
    exact (summable_sum fun l _ => (summable_norm_term hr (mulX l (D l)) E').of_norm).norm
  set c : (σ →₀ ℕ) → ℂ := fun α => (mfact α : ℂ) * coeff α (E : MvPowerSeries σ ℂ) *
    coeff α (E' : MvPowerSeries σ ℂ) with hc
  have hpow : ∀ s : ℝ, s ≠ 0 → ∀ n : ℕ, (n : ℂ) * (s : ℂ) ^ (n - 1) = (s : ℂ)⁻¹ * (n * (s : ℂ) ^ n) := by
    intro s hs n
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun α (s : ℝ) => term s E.1 E'.1 α)
    (g' := fun α (s : ℝ) => (α.degree : ℂ) * (s : ℂ) ^ (α.degree - 1) * c α) hsum isOpen_Ioo
    (isPreconnected_Ioo (a := 0) (b := r))
    (fun α s _ => ((hasDerivAt_pow α.degree (s : ℂ)).comp_ofReal).mul_const (c α))
    (fun α s hs => by
      have e : r⁻¹ * ‖(α.degree : ℂ) * term r E.1 E'.1 α‖ = ‖(α.degree : ℂ) * (r : ℂ) ^ (α.degree - 1) * c α‖ := by
        rw [hpow r hr.1.ne', mul_assoc, mul_assoc, norm_mul (r : ℂ)⁻¹, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        rfl
      rw [e]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg hs.1.le]
      gcongr
      exacts [hs.1.le, hs.2.le])
    ⟨ht.1, htr⟩ (summable_norm_term ht E E').of_norm ⟨ht.1, htr⟩
  refine key.congr_deriv ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
  apply mul_left_cancel₀ ht0
  rw [Finset.mul_sum, ← tsum_mul_left]
  simp only [← fun l => pr_mulX ht (D l) (h' l)]
  simp only [pr_apply]
  rw [← Summable.tsum_finsetSum fun l _ => (summable_norm_term ht (mulX l (D l)) E').of_norm]
  refine tsum_congr fun α => ?_
  rw [hterm, hpow t ht.1.ne', term]
  simp only [hc]
  field_simp
end GlobalTheory.GaussInner
