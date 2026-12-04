-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_elementary_diag_elementary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:00.930171+00:00
-- url     : https://prove2.me/submissions/a3c8b070-2d99-4695-94ae-d79caa91adf7

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Theorems.hex_d1.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_quotient_map_equiv
import Theorems.hex_f0.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_quotient_map_of_inverse
import Theorems.hex_ac.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_row_action_equiv_coe
import Theorems.hex_01.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_span_map_elementary
import Theorems.hex_cf.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_span_map_unit_scalar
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (O : Subring ℂ) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
variable {O}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (K₁ K₂ K₁' K₂' Dm Dp : Matrix (Fin r) (Fin r) ℂ) (h₁ : K₁ ∈ bwA_EO O r) (h₂ : K₂ ∈ bwA_EO O r)
    (h₁' : K₁' ∈ bwA_EO O r) (h₂' : K₂' ∈ bwA_EO O r) (e12 : K₁' * K₁ = 1) (e21 : K₂ * K₂' = 1) (e22 : K₂' * K₂ = 1)
    (hDD : Dm * Dp = 1) (hDD' : Dp * Dm = 1) (c : ℂ) (hc : c ≠ 0) (η : Oˣ) :
    Module.length O (((bwA_span O hn ν).map (mvPolynomialRowLinearMap O (K₁ * Dm * K₂))).map (mvPolynomialScalingMap O c) ⧸
        ((bwA_span O hn ν).map (mvPolynomialScalingMap O (c * ((η : O) : ℂ)))).comap
          (((bwA_span O hn ν).map (mvPolynomialRowLinearMap O (K₁ * Dm * K₂))).map (mvPolynomialScalingMap O c)).subtype) =
      Module.length O (bwA_span O hn ν ⧸ ((bwA_span O hn ν).map (mvPolynomialRowLinearMap O Dp)).comap (bwA_span O hn ν).subtype) := by
  have e11 : K₁ * K₁' = 1 := by
    rw [← Matrix.inv_eq_left_inv e12]
    exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse e12)
  have hcompR : ∀ g h : Matrix (Fin r) (Fin r) ℂ,
      (mvPolynomialRowLinearMap O (n := n) h).comp (mvPolynomialRowLinearMap O g) = mvPolynomialRowLinearMap O (g * h) :=
    fun g h => LinearMap.ext fun f => row_action_comp g h f
  have hR1 : mvPolynomialRowLinearMap O (n := n) (1 : Matrix (Fin r) (Fin r) ℂ) = LinearMap.id :=
    LinearMap.ext fun f => row_action_one f
  have hSS : ∀ a b : ℂ, (mvPolynomialScalingMap O (r := r) (n := n) a).comp (mvPolynomialScalingMap O b) = mvPolynomialScalingMap O (a * b) := by
    intro a b
    refine LinearMap.ext fun f => ?_
    show a • (b • f) = (a * b) • f
    rw [smul_smul]
  have hNiN : K₂' * Dp * K₁' * (K₁ * Dm * K₂) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K₁' K₁, e12, Matrix.one_mul, ← Matrix.mul_assoc Dp Dm, hDD', Matrix.one_mul, e22]
  have hNNi : K₁ * Dm * K₂ * (K₂' * Dp * K₁') = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc K₂ K₂', e21, Matrix.one_mul, ← Matrix.mul_assoc Dm Dp, hDD, Matrix.one_mul, e11]
  have h1 : ∀ x, ((mvPolynomialScalingMap O c).comp (mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂)))
      (((mvPolynomialRowLinearMap O (n := n) (K₂' * Dp * K₁')).comp (mvPolynomialScalingMap O c⁻¹)) x) = x := by
    intro x
    show mvPolynomialScalingMap O c (mvPolynomialRowLinearMap O (K₁ * Dm * K₂) (mvPolynomialRowLinearMap O (K₂' * Dp * K₁') (mvPolynomialScalingMap O c⁻¹ x))) = x
    rw [row_action_comp, hNiN, row_action_one]
    show c • (c⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 : ∀ x, ((mvPolynomialRowLinearMap O (n := n) (K₂' * Dp * K₁')).comp (mvPolynomialScalingMap O c⁻¹))
      (((mvPolynomialScalingMap O c).comp (mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂))) x) = x := by
    intro x
    show mvPolynomialRowLinearMap O (K₂' * Dp * K₁') (mvPolynomialScalingMap O c⁻¹ (mvPolynomialScalingMap O c (mvPolynomialRowLinearMap O (K₁ * Dm * K₂) x))) = x
    have hcc : mvPolynomialScalingMap O c⁻¹ (mvPolynomialScalingMap O c (mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂) x)) = mvPolynomialRowLinearMap O (K₁ * Dm * K₂) x := by
      show c⁻¹ • (c • mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂) x) = mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂) x
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hcc, row_action_comp, hNNi, row_action_one]
  have hA : ((bwA_span O hn ν).map (mvPolynomialRowLinearMap O (K₁ * Dm * K₂))).map (mvPolynomialScalingMap O c) =
      (bwA_span O hn ν).map ((mvPolynomialScalingMap O c).comp (mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂))) := by
    rw [Submodule.map_comp]
  have hB : (bwA_span O hn ν).map (mvPolynomialScalingMap O (c * ((η : O) : ℂ))) =
      ((bwA_span O hn ν).map (mvPolynomialRowLinearMap O (n := n) (K₂' * Dp * K₁'))).map
        ((mvPolynomialScalingMap O c).comp (mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂))) := by
    rw [← Submodule.map_comp]
    have hF : ((mvPolynomialScalingMap O c).comp (mvPolynomialRowLinearMap O (n := n) (K₁ * Dm * K₂))).comp (mvPolynomialRowLinearMap O (n := n) (K₂' * Dp * K₁')) =
        mvPolynomialScalingMap O c := by
      rw [LinearMap.comp_assoc, hcompR, hNiN, hR1, LinearMap.comp_id]
    rw [hF, ← hSS, Submodule.map_comp, weyl_span_map_unit_scalar hn ν η]
  rw [hA, hB, length_quotient_map_of_inverse _ _ h1 h2]
  have hRNi : (bwA_span O hn ν).map (mvPolynomialRowLinearMap O (n := n) (K₂' * Dp * K₁')) =
      ((bwA_span O hn ν).map (mvPolynomialRowLinearMap O Dp)).map (mvPolynomialRowLinearMap O K₁') := by
    have hc3 : mvPolynomialRowLinearMap O (n := n) (K₂' * Dp * K₁') = (mvPolynomialRowLinearMap O K₁').comp ((mvPolynomialRowLinearMap O Dp).comp (mvPolynomialRowLinearMap O K₂')) := by
      rw [hcompR, hcompR]
    rw [hc3, Submodule.map_comp, Submodule.map_comp, weyl_span_map_elementary hn ν K₂' K₂ h₂' h₂ e21]
  rw [hRNi]
  have hfix : (bwA_span O hn ν).map (mvPolynomialRowLinearMap O (n := n) K₁') = bwA_span O hn ν := weyl_span_map_elementary hn ν K₁' K₁ h₁' h₁ e11
  have hlen := length_quotient_map_equiv (mvPolynomialRowLinearEquiv (O := O) (n := n) K₁' K₁ e12 e11) (bwA_span O hn ν)
    ((bwA_span O hn ν).map (mvPolynomialRowLinearMap O Dp))
  rw [row_action_equiv_coe, hfix] at hlen
  exact hlen
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
