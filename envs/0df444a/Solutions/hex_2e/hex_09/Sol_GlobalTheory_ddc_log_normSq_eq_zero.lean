-- Prove2me | solution 1 for GlobalTheory.ddc_log_normSq_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:05.894377+00:00
-- url     : https://prove2.me/submissions/e72eac45-6fae-4fd7-aaee-60b17a98cba0

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonic
import Theorems.hex_0b.hex_5a.Thm_GlobalTheory_ddc_congr_of_eventuallyEq
import Theorems.hex_0d.hex_33.Thm_GlobalTheory_ddc_re_eq_zero
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {s : Set (Pt E g)} {φ : Pt E g → ℂ} (hs : IsOpen s)
    (hφ : DifferentiableOn ℂ φ s) (hne : ∀ P ∈ s, φ P ≠ 0) :
    ∀ P ∈ s, ∀ v w : Pt E g, ddc (fun Q => Real.log (‖φ Q‖ ^ 2)) P v w = 0 := by
  intro P hP v w
  set c := φ P with hc
  have hc0 : c ≠ 0 := hne P hP
  set s' := s ∩ {Q | φ Q / c ∈ Complex.slitPlane} with hs'
  have hcont : ContinuousAt (fun Q => φ Q / c) P :=
    (hφ.differentiableAt (hs.mem_nhds hP)).continuousAt.div_const c
  have h1 : φ P / c ∈ Complex.slitPlane := by
    rw [← hc, div_self hc0]; exact Complex.one_mem_slitPlane
  have hs'n : s' ∈ 𝓝 P :=
    Filter.inter_mem (hs.mem_nhds hP) (hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1))
  set f : Pt E g → ℂ := fun Q => 2 * Complex.log (φ Q / c) + ((Real.log (‖c‖ ^ 2) : ℝ) : ℂ)
  have hfd : DifferentiableOn ℂ f s' := by
    intro Q hQ
    have hq0 : DifferentiableWithinAt ℂ φ s' Q :=
      (hφ Q hQ.1).mono (fun x hx => hx.1)
    have hq : DifferentiableWithinAt ℂ (fun Q => φ Q / c) s' Q := by
      simpa only [div_eq_mul_inv] using hq0.mul_const c⁻¹
    exact ((hq.clog hQ.2).const_mul 2).add_const _
  have hfa : AnalyticAt ℂ f P := GlobalTheory.SCV.analyticAt_of_differentiableOn hfd hs'n
  have heq : (fun Q => Real.log (‖φ Q‖ ^ 2)) =ᶠ[𝓝 P] fun Q => (f Q).re := by
    filter_upwards [hs'n] with Q hQ
    have hQ0 : φ Q ≠ 0 := hne Q hQ.1
    have e : (f Q).re = 2 * (Complex.log (φ Q / c)).re + Real.log (‖c‖ ^ 2) := by simp [f]
    rw [e, Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hQ0) (norm_ne_zero_iff.mpr hc0),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [ddc_congr_of_eventuallyEq heq, ddc_re_eq_zero hfa]
end GlobalTheory
