-- Prove2me | solution 1 for GlobalTheory.FlatRigidity.normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:15:44.875568+00:00
-- url     : https://prove2.me/submissions/88beb919-6a41-48fe-918f-d667bfd19bdf

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_FlatRigidity_transl_mem
import Theorems.hex_90.hex_93.Thm_GlobalTheory_FlatRigidity_differentiableOn_transl
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_FlatRigidity_differentiableOn_thF
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_FlatRigidity_thF_ne
import Theorems.hex_b2.hex_f8.Thm_GlobalTheory_FlatRigidity_eq_const_of_norm_eq_one
import Theorems.hex_2b.hex_fa.Thm_GlobalTheory_FlatRigidity_nonempty_of_sc
import Theorems.hex_9f.hex_d6.Thm_GlobalTheory_FlatRigidity_preconnected_of_sc
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
import Theorems.hex_fb.hex_4a.Thm_GlobalTheory_T_chernIsFlat_exp_neg_im_quadratic
import Theorems.hex_f9.hex_20.Thm_GlobalTheory_T_pluriharmonic_is_real_part_holomorphic
import Theorems.hex_a7.hex_b2.Thm_GlobalTheory_T_simply_connected_cover
import Theorems.hex_1d.hex_9d.Thm_GlobalTheory_T_theta_metric_translation_invariant
import Theorems.hex_d1.hex_4b.Thm_P2M_GlobalTheory_T_ddc_sub_of_contDiffOn__c9a8d313139e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatRigidity
theorem _root_.solution [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (hB : SimplyConnectedSpace B) {M : Submodule ℤ (Fl g)}
    {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ} (hj : IsFactor B τ M j) (hh : IsMetric B τ M j h)
    (hc : ChernIsFlat B τ h) :
    ∃ (φ : Pt E g → ℂ) (κ : Fl g → ℂ), IsBundleIso B τ M j (fun l P => κ l * thF τ l P) φ ∧
      IsIsometry B h (thM τ) φ ∧ ∀ l ∈ M, ‖κ l‖ = 1 := by
  have hU : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  obtain ⟨hθm, hθc⟩ := GlobalTheory.T.chernIsFlat_exp_neg_im_quadratic (E := E) hτ
  have hθs : ContDiffOn ℝ ∞ (thM τ) (cov B g) := hθm.1
  have hθp : ∀ P ∈ cov B g, 0 < thM τ P := fun P _ => Real.exp_pos _
  have hθi : ∀ x : Fl g, ∀ P ∈ cov B g, thM τ (transl τ x P) * ‖thF τ x P‖ ^ 2 = thM τ P :=
    GlobalTheory.T.theta_metric_translation_invariant hτ
  have hl1 : ContDiffOn ℝ ∞ (fun Q => Real.log (h Q)) (cov B g) :=
    hh.1.log fun P hP => (hh.2.1 P hP).ne'
  have hl2 : ContDiffOn ℝ ∞ (fun Q => Real.log (thM τ Q)) (cov B g) :=
    hθs.log fun P hP => (hθp P hP).ne'
  set u : Pt E g → ℝ := fun Q => Real.log (h Q) - Real.log (thM τ Q) with hu
  have hus : ContDiffOn ℝ ∞ u (cov B g) := hl1.sub hl2
  have hddc : ∀ P ∈ cov B g, ∀ v w : Pt E g, ddc u P v w = 0 := by
    intro P hP v w
    rw [hu, GlobalTheory.T.ddc_sub_of_contDiffOn' _ _ hU (hl1.of_le (WithTop.coe_le_coe.2 le_top))
      (hl2.of_le (WithTop.coe_le_coe.2 le_top)) P hP v w]
    have e1 := hc P hP v w
    have e2 := hθc P hP v w
    change -ddc (fun Q => Real.log (thM τ Q)) P v w = om0 τ P ![v, w] at e2
    linarith
  obtain ⟨F, hFd, hFr⟩ := GlobalTheory.T.pluriharmonic_is_real_part_holomorphic u hU (GlobalTheory.T.simply_connected_cover hB) hus hddc
  set φ : Pt E g → ℂ := fun P => Complex.exp (F P / 2) with hφ
  have hφd : DifferentiableOn ℂ φ (cov B g) := DifferentiableOn.cexp (by simpa only [div_eq_mul_inv] using hFd.mul_const (2⁻¹ : ℂ))
  have hφn : ∀ P, φ P ≠ 0 := fun P => Complex.exp_ne_zero _
  have hφs : ∀ P ∈ cov B g, thM τ P * ‖φ P‖ ^ 2 = h P := by
    intro P hP
    rw [hφ, Complex.norm_exp, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (F P / 2).re = u P := by
      rw [← hFr P hP]; simp; ring
    rw [this, hu, Real.exp_sub, Real.exp_log (hh.2.1 P hP), Real.exp_log (hθp P hP)]
    field_simp [(hθp P hP).ne']
  set k : Fl g → Pt E g → ℂ := fun l P => φ (transl τ l P) * j l P / (thF τ l P * φ P) with hk
  have hk1 : ∀ l ∈ M, ∀ P ∈ cov B g, ‖k l P‖ = 1 := by
    intro l hl P hP
    have A := hφs _ (transl_mem τ l hP)
    have Bq := hφs P hP
    have C := hh.2.2 l hl P hP
    have D := hθi l P hP
    have key : thM τ (transl τ l P) * (‖φ (transl τ l P)‖ ^ 2 * ‖j l P‖ ^ 2) =
        thM τ (transl τ l P) * (‖thF τ l P‖ ^ 2 * ‖φ P‖ ^ 2) := by
      linear_combination ‖j l P‖ ^ 2 * A + C - ‖φ P‖ ^ 2 * D - Bq
    have key' := mul_left_cancel₀ (hθp _ (transl_mem τ l hP)).ne' key
    have hpos : 0 < ‖thF τ l P‖ ^ 2 * ‖φ P‖ ^ 2 := by
      have := norm_pos_iff.2 (thF_ne τ l P)
      have := norm_pos_iff.2 (hφn P)
      positivity
    have hsq : ‖k l P‖ ^ 2 = 1 := by
      simp only [hk, norm_div, norm_mul, div_pow, mul_pow]
      rw [key', div_self hpos.ne']
    have := norm_nonneg (k l P)
    nlinarith [sq_nonneg (‖k l P‖ - 1), sq_nonneg (‖k l P‖ + 1)]
  have hkc : ∀ l ∈ M, ∃ c : ℂ, ∀ P ∈ cov B g, k l P = c := by
    intro l hl
    refine eq_const_of_norm_eq_one hτ.1 (preconnected_of_sc hB) (k l) ?_ (hk1 l hl)
    simp only [hk, div_eq_mul_inv]
    exact ((hφd.comp (differentiableOn_transl hτ l) fun P hP => transl_mem τ l hP).mul
      ((hj.1 l hl).1)).mul (((differentiableOn_thF hτ l).mul hφd).inv fun P _ =>
      mul_ne_zero (thF_ne _ _ _) (hφn P))
  choose! κ hκ using hkc
  obtain ⟨b₀, hb₀⟩ := nonempty_of_sc hB
  have hP₀ : ((b₀, 0) : Pt E g) ∈ cov B g := ⟨hb₀, Set.mem_univ _⟩
  refine ⟨φ, κ, ⟨hφd, fun P _ => hφn P, fun l hl P hP => ?_⟩, hφs, fun l hl => ?_⟩
  · show φ (transl τ l P) * j l P = κ l * thF τ l P * φ P
    have := hκ l hl P hP
    simp only [hk] at this
    rw [← this]
    field_simp [thF_ne τ l P, hφn P]
  · rw [← hκ l hl _ hP₀]
    exact hk1 l hl _ hP₀
end GlobalTheory.FlatRigidity
