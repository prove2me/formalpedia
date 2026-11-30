-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.stDecay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:59.37062+00:00
-- url     : https://prove2.me/submissions/73902673-c52c-4bc4-8434-c81e3425d732

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_7c.hex_23.Thm_Formalism_MainNotions_BridgeCPX_Cls_rdWord
import Theorems.hex_49.hex_eb.Thm_Formalism_MainNotions_BridgeCPX_Cls_bound
import Theorems.hex_3e.hex_d7.Thm_Formalism_MainNotions_BridgeCPX_Cls_smooth
import Theorems.hex_fd.hex_63.Thm_Formalism_MainNotions_BridgeCPX_sig_of_cayley
import Theorems.hex_98.hex_da.Thm_Formalism_MainNotions_BridgeCPX_coefT_Cls
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_exists_highest_weight_unit
import Theorems.hex_72.hex_29.Thm_Formalism_MainNotions_BridgeLemma_hs_unitary_conj
import Theorems.hex_d3.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_one_le_hilbert_schmidt_of_mem
import Theorems.hex_32.hex_f4.Thm_Formalism_MainNotions_BridgeLemma_poly_decay_of_decay_statement
import Theorems.hex_ef.hex_20.Thm_Formalism_MainNotions_BridgeLemma_star_projection_is_orth_proj
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ea.hex_b6.Thm_Formalism_MainNotions_nS_cast
import Theorems.hex_fd.hex_4a.Thm_Formalism_MainNotions_six_le_n
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (D : D7) {c C₁ : ℝ} (hc : 0 < c) (hc8 : c ≤ 1 / 8) (hC1 : 120 ≤ C₁)
    (ha2 : PlaceDegreeData.adm2 D) (h1 : PlaceDegreeData.DiscreteSeriesDecayBound D) (hadm : HCAdmDS) : UnitaryLevelOperators.stDecay D c C₁ := by
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine ⟨hc, by linarith, hC1, fun k0 hk L hgap f hf mm => ?_⟩
  obtain ⟨Pc, hPc, hDS⟩ := L.hσ
  have hP : IsCay L.ε (Formalism.QuantumDeterminants.Hpk (k0 + 1) D.R.rS) Pc := ⟨hPc.2, hPc.1.2⟩
  have hσ : IsURepOn (UJset L.ε) (fun g => L.σ (Pc⁻¹ * g * Pc)) := hDS.2.2.1
  have hirr : IsIrredOn (UJset L.ε) (fun g => L.σ (Pc⁻¹ * g * Pc)) := hDS.2.2.2.1
  obtain ⟨w, hw⟩ := exists_highest_weight_unit L.ε L.lam _ hDS
  have hw0 : w ≠ 0 := by
    intro h0
    have := hw.1
    rw [h0, norm_zero] at this
    norm_num at this
  have hlow : IsLowUnit L.ε L.lam (fun g => L.σ (Pc⁻¹ * g * Pc)) w := ⟨hw.1, hw.2.1⟩
  have : FiniteDimensional ℂ (lowKSub L.ε L.lam (fun g => L.σ (Pc⁻¹ * g * Pc))) :=
    (ha2 _ L.ε L.lam L.hlam L.Hs _ hDS).1.1
  have hE := star_projection_is_orth_proj (lowKSub L.ε L.lam (fun g => L.σ (Pc⁻¹ * g * Pc)))
  obtain ⟨hp, hq⟩ := sig_of_cayley (k0 + 1) D.R.rS L.ε Pc hPc
  set h : ℝ := UnitaryLevelOperators.ncGap L.ε L.lam with hh
  have hgapAt : Formalism.QuantumDeterminants.GapAtLeast L.ε L.lam h := fun a b hab =>
    csInf_le ⟨0, by rintro d ⟨a, b, _, rfl⟩; exact abs_nonneg _⟩ ⟨a, b, hab, rfl⟩
  have hmin : min (pOf L.ε) (qOf L.ε) = D.R.rS + 1 := by rw [hp, hq]; omega
  have hm := two_rS_add_two D
  have hmR : (2 : ℝ) * ((D.R.rS + 1 : ℕ) : ℝ) = (D.R.m : ℝ) := by rw [← hm]; push_cast; ring
  have hm2 : (2 : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast D.R.two_le_m
  have hN : ((2 * D.R.rS + (k0 + 1) + 1 : ℕ) : ℝ) = (D.R.r : ℝ) := by rw [hk]; exact nS_cast D
  have hN6 := six_le_n D
  set N : ℝ := (D.R.r : ℝ) with hNdef
  set m : ℝ := (D.R.m : ℝ) with hmdef
  have hth : 120 * ((2 * D.R.rS + (k0 + 1) + 1 : ℕ) : ℝ) *
      ((min (pOf L.ε) (qOf L.ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by
    rw [hmin, hN]
    refine le_trans ?_ hgap
    have hqm : ((D.R.rS + 1 : ℕ) : ℝ) = m / 2 := by linarith
    rw [hqm]
    have e0 : 0 ≤ (m / 2) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by linarith)) e0
  have hh0 : 0 ≤ h := le_trans (by positivity) hth
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
  set A : ℝ := c * h * m ^ (-(1 : ℝ) / 2) with hA
  have hmpow : m ^ (-(1 : ℝ) / 2) = (Real.sqrt m)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
    norm_num
  have hA0 : 0 ≤ A := by rw [hA, hmpow]; positivity
  have hAle : A ≤ h / (8 * Real.sqrt m) := by
    rw [hA, hmpow, div_eq_mul_inv, mul_inv]
    have : 0 ≤ h * (Real.sqrt m)⁻¹ := by positivity
    nlinarith
  obtain ⟨C0, hC0, hdec⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ γ : UJ L.ε,
      ‖⟪w, L.σ (Pc⁻¹ * umat γ * Pc) w⟫_ℂ‖ ≤ C0 * Real.sqrt (hs (umat γ)) ^ (-A) := by
    refine ⟨Real.sqrt ((2 * D.R.rS + (k0 + 1) + 1 : ℕ) : ℝ) ^ (h / (8 * Real.sqrt m)) *
      Real.exp (h / (8 * Real.sqrt m) / Real.sqrt m), ?_, fun γ => ?_⟩
    rotate_left
    · have key := poly_decay_of_decay_statement D h1 _ L.ε L.lam L.hlam L.Hs _ hDS _ hE h hgapAt hth
        (by rw [hmin]; omega) w hlow (umat γ) (umat_mem γ)
      rw [hmin, hmR] at key
      refine le_trans key ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le
      · exact Real.one_le_sqrt.2 (one_le_hilbert_schmidt_of_mem _ _ (umat_mem γ) ⟨0, by omega⟩)
      · linarith
    · positivity
  have hcls := coefT_Cls hPc hσ hirr (hadm _ L.ε L.lam L.Hs _ hDS) hw0 hf
  refine ⟨Cls_smooth hP hσ w hcls, fun ws _ hws => ?_⟩
  obtain ⟨C, hC⟩ := Cls_bound hP hσ w hA0 hC0 hdec (Cls_rdWord hP hσ w hcls ws hws)
  refine ⟨max C 0 * 2 ^ A, fun g hg => ?_⟩
  have e1 : (∑ i, ∑ j, Complex.normSq (g i j)) = hs g := by
    unfold hs; simp only [Complex.normSq_eq_norm_sq]
  rw [e1]
  have hs1 : 1 ≤ Real.sqrt (hs g) := by
    rw [← hs_unitary_conj Pc g hP.1]
    exact Real.one_le_sqrt.2 (one_le_hilbert_schmidt_of_mem _ _ (cj_mem hP hg) ⟨0, by omega⟩)
  refine le_trans (hC g hg) ?_
  set s := Real.sqrt (hs g) with hs_def
  have p1 : 0 < s ^ A := Real.rpow_pos_of_pos (by linarith) _
  have p2 : 0 < (1 + s) ^ A := Real.rpow_pos_of_pos (by linarith) _
  have e2 : (1 + s) ^ A ≤ 2 ^ A * s ^ A := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hA0
  have e3 : s ^ (-A) ≤ 2 ^ A * (1 + s) ^ (-A) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ p2,
      inv_mul_le_iff₀ p1]
    linarith
  calc C * s ^ (-A) ≤ max C 0 * s ^ (-A) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    _ ≤ max C 0 * (2 ^ A * (1 + s) ^ (-A)) := mul_le_mul_of_nonneg_left e3 (le_max_right _ _)
    _ = _ := by ring
end Formalism.MainNotions.BridgeCPX
