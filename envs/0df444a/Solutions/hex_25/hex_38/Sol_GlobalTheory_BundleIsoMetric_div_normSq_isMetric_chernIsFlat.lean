-- Prove2me | solution 1 for GlobalTheory.BundleIsoMetric.div_normSq_isMetric_chernIsFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:51:08.651736+00:00
-- url     : https://prove2.me/submissions/721adbd0-9b1f-42cd-a1c2-a75e018b2b23

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlat
import Theorems.hex_5b.hex_61.Thm_GlobalTheory_BundleIsoMetric_ddc_eq_sub_of_eqOn
import Theorems.hex_2f.hex_8f.Thm_GlobalTheory_SCV_contDiffOn_of_differentiableOn
import Theorems.hex_07.hex_e5.Thm_GlobalTheory_T_log_norm_sq_holomorphic_ddc_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoMetric
namespace GlobalTheory.BundleIsoMetric
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j j' : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ)
    (φ : Pt E g → ℂ), IsMetric B τ M j h → ChernIsFlat B τ h → IsBundleIso B τ M j j' φ →
    IsMetric B τ M j' (fun P => h P / ‖φ P‖ ^ 2) ∧
      ChernIsFlat B τ (fun P => h P / ‖φ P‖ ^ 2) := by
  intro g E _ _ _ B τ hτ M j j' h φ hm hc hi
  obtain ⟨hsm, hpos, haut⟩ := hm
  obtain ⟨hφd, hφ0, hφa⟩ := hi
  have hU : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hφc : ContDiffOn ℂ ∞ φ (cov B g) := GlobalTheory.SCV.contDiffOn_of_differentiableOn hU hφd ∞
  have hφs : ContDiffOn ℝ ∞ φ (cov B g) := hφc.restrict_scalars ℝ
  have hn : ContDiffOn ℝ ∞ (fun P => ‖φ P‖ ^ 2) (cov B g) :=
    (contDiff_norm_sq ℝ).comp_contDiffOn hφs
  have hnpos : ∀ P ∈ cov B g, 0 < ‖φ P‖ ^ 2 := fun P hP =>
    pow_pos (norm_pos_iff.2 (hφ0 P hP)) 2
  have htr : ∀ l P, P ∈ cov B g → transl τ l P ∈ cov B g := fun l P hP =>
    ⟨hP.1, Set.mem_univ _⟩
  refine ⟨⟨hsm.div hn fun P hP => (hnpos P hP).ne', fun P hP => div_pos (hpos P hP) (hnpos P hP),
    ?_⟩, ?_⟩
  · intro l hl P hP
    have e1 := haut l hl P hP
    have e2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hφa l hl P hP)
    simp only [norm_mul, mul_pow] at e2
    have a := hnpos _ (htr l P hP)
    have b := hnpos P hP
    rw [div_mul_eq_mul_div, div_eq_div_iff a.ne' b.ne']
    linear_combination (-h (transl τ l P)) * e2 + ‖φ (transl τ l P)‖ ^ 2 * e1
  · intro P hP v w
    have hlog := ddc_eq_sub_of_eqOn hU (u := fun Q => Real.log (h Q / ‖φ Q‖ ^ 2))
      (u₁ := fun Q => Real.log (h Q)) (u₂ := fun Q => Real.log (‖φ Q‖ ^ 2))
      (hsm.log fun Q hQ => (hpos Q hQ).ne') (hn.log fun Q hQ => (hnpos Q hQ).ne')
      (fun Q hQ => Real.log_div (hpos Q hQ).ne' (hnpos Q hQ).ne') hP v w
    rw [hlog, GlobalTheory.T.log_norm_sq_holomorphic_ddc_zero _ φ hU hφd hφ0 P hP v w, sub_zero]
    exact hc P hP v w
end GlobalTheory.BundleIsoMetric
