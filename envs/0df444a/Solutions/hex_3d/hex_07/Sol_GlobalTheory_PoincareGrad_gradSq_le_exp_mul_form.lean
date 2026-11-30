-- Prove2me | solution 1 for GlobalTheory.PoincareGrad.gradSq_le_exp_mul_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:29.004452+00:00
-- url     : https://prove2.me/submissions/87e4ad83-fe85-489f-b4fd-dcc8e1cb0c6f

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_21.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotentialStatement
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_30.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSectionSqSmoothStatement
import Definitions.hex_03.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentityStatement
import Definitions.hex_f4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormulaStatement
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_9c.Thm_GlobalTheory_T_form_bounded_by_positive_potential
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_T_log_norm_gradient_levi_identity
import Theorems.hex_bb.hex_79.Thm_GlobalTheory_T_norm_section_sq_smooth
import Theorems.hex_23.hex_27.Thm_GlobalTheory_T_potential_smooth_in_chart
import Theorems.hex_aa.hex_c0.Thm_GlobalTheory_T_section_norm_local_formula
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
namespace GlobalTheory.PoincareGrad
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (K : LocPot X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsPotential A K → IsPosPot A K → IsBoundary A L s D → ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w, gradSqAt ψ (rComp L s i) z w ≤ C * Real.exp (rComp L s i (ψ.symm z)) * formAt ψ K z w := by
  intro e X _ _ _ A K m L s D hK hKpos hB
  have hcmp := @GlobalTheory.T.form_bounded_by_positive_potential
  obtain ⟨C0, hC0, hK0⟩ := hcmp A K K hK hK hKpos
  have hKnn : ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ → ∀ z ∈ ψ.target, ∀ w,
      0 ≤ formAt ψ K z w := fun ψ hψ z hz w => by
    have h1 := hK0 ψ hψ z hz w
    have h2 := abs_nonneg (formAt ψ K z w)
    exact nonneg_of_mul_nonneg_right (h2.trans h1) hC0
  have h1 : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ →
      ∀ z ∈ ψ.target, ∀ w, |formAt ψ (LocPot.ofFun (fun y => normSec (L i) (s i) y ^ 2)) z w|
        ≤ C * formAt ψ K z w := fun i =>
    hcmp A _ K (isPotential_ofFun A _ (GlobalTheory.T.norm_section_sq_smooth A (L i) (s i) (hB i).1 (hB i).2.1)) hK hKpos
  have h2 : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ →
      ∀ z ∈ ψ.target, ∀ w, |formAt ψ (L i) z w| ≤ C * formAt ψ K z w := fun i =>
    hcmp A (L i) K (hB i).1 hK hKpos
  choose C1 hC1 hb1 using h1
  choose C2 hC2 hb2 using h2
  have hCpos : 0 < ∑ j, (C1 j + C2 j) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (add_pos (hC1 j) (hC2 j)).le) one_pos
  refine ⟨∑ j, (C1 j + C2 j) + 1, hCpos, ?_⟩
  intro i ψ hψ z hz hzD w
  set x := ψ.symm z with hx
  set N : (Fin e → ℂ) → ℝ := fun y => normSec (L i) (s i) (ψ.symm y) ^ 2 with hN
  obtain ⟨hh, hh0, hev⟩ := GlobalTheory.T.section_norm_local_formula A L s D hB i ψ hψ z hz hzD
  have hΦ : ContDiffAt ℝ 2 ((L i).φ x ∘ ψ.symm) z :=
    (GlobalTheory.T.potential_smooth_in_chart A (L i) (hB i).1 ψ hψ z hz).of_le (WithTop.coe_le_coe.2 le_top)
  have key := GlobalTheory.T.log_norm_gradient_levi_identity _ _ N z w hh hh0 hΦ hev

  have hNpos : 0 < N z := by
    have h3 : N z = ‖s i x x‖ ^ 2 * Real.exp (-2 * (L i).φ x x) := hev.eq_of_nhds
    rw [h3]; positivity

  have hgrad : gradSqAt ψ (rComp L s i) z w = Real.exp (rComp L s i x - Real.exp 1) *
      (ddcAt ψ (fun y => normSec (L i) (s i) y ^ 2) z w + N z * formAt ψ (L i) z w) := by
    have hr : rComp L s i x - Real.exp 1 = -Real.log (N z) := by
      simp only [rComp]; rw [show N z = normSec (L i) (s i) x ^ 2 from rfl]; ring
    have hc : (rComp L s i ∘ ψ.symm) = fun y => Real.exp 1 - Real.log (N y) := rfl
    rw [hr, Real.exp_neg, Real.exp_log hNpos]
    unfold gradSqAt ddcAt formAt
    rw [hc]
    have hc2 : ((fun y => normSec (L i) (s i) y ^ 2) ∘ ψ.symm) = N := rfl
    rw [hc2]
    have hNne : N z ≠ 0 := hNpos.ne'
    have hk : 1 / Real.pi * levi N z w + N z * (2 / Real.pi * levi ((L i).φ x ∘ ψ.symm) z w) =
        1 / Real.pi * (((fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z w) ^ 2 +
          (fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z (Complex.I • w)) ^ 2) / 4 * N z) := by
      rw [key]; ring
    rw [hk]
    field_simp
  have hddc : ddcAt ψ (fun y => normSec (L i) (s i) y ^ 2) z w
      = formAt ψ (LocPot.ofFun (fun y => normSec (L i) (s i) y ^ 2)) z w / 2 := by
    simp only [ddcAt, formAt, LocPot.ofFun]; ring
  have hN1 : N z ≤ 1 := by
    have h4 := (hB i).2.2.2 x
    have h5 : 0 ≤ normSec (L i) (s i) x := by unfold normSec; positivity
    simp only [hN]
    nlinarith
  set F := formAt ψ K z w
  have hF := hKnn ψ hψ z hz w
  have b1 := hb1 i ψ hψ z hz w
  have b2 := hb2 i ψ hψ z hz w
  have hsum : C1 i + C2 i ≤ ∑ j, (C1 j + C2 j) + 1 := by
    have := Finset.single_le_sum (f := fun j => C1 j + C2 j)
      (fun j _ => (add_pos (hC1 j) (hC2 j)).le) (Finset.mem_univ i)
    linarith
  have hbr : ddcAt ψ (fun y => normSec (L i) (s i) y ^ 2) z w + N z * formAt ψ (L i) z w
      ≤ (∑ j, (C1 j + C2 j) + 1) * F := by
    rw [hddc]
    have e1 := le_abs_self (formAt ψ (LocPot.ofFun (fun y => normSec (L i) (s i) y ^ 2)) z w)
    have e2 : N z * formAt ψ (L i) z w ≤ |formAt ψ (L i) z w| := by
      calc N z * formAt ψ (L i) z w ≤ N z * |formAt ψ (L i) z w| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hNpos.le
        _ ≤ 1 * |formAt ψ (L i) z w| := mul_le_mul_of_nonneg_right hN1 (abs_nonneg _)
        _ = _ := one_mul _
    have e3 : (C1 i + C2 i) * F ≤ (∑ j, (C1 j + C2 j) + 1) * F := mul_le_mul_of_nonneg_right hsum hF
    nlinarith [hC1 i]
  have hE : Real.exp (rComp L s i x - Real.exp 1) ≤ Real.exp (rComp L s i x) :=
    Real.exp_le_exp.2 (by linarith [Real.exp_pos 1])
  rw [hgrad]
  calc Real.exp (rComp L s i x - Real.exp 1) *
        (ddcAt ψ (fun y => normSec (L i) (s i) y ^ 2) z w + N z * formAt ψ (L i) z w)
      ≤ Real.exp (rComp L s i x - Real.exp 1) * ((∑ j, (C1 j + C2 j) + 1) * F) :=
        mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
    _ ≤ Real.exp (rComp L s i x) * ((∑ j, (C1 j + C2 j) + 1) * F) :=
        mul_le_mul_of_nonneg_right hE (mul_nonneg hCpos.le hF)
    _ = (∑ j, (C1 j + C2 j) + 1) * Real.exp (rComp L s i x) * F := by ring
end GlobalTheory.PoincareGrad
