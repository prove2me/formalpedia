-- Prove2me | solution 1 for GlobalTheory.HoloLog.differentiableAt_of_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:28.672879+00:00
-- url     : https://prove2.me/submissions/05cde7cf-22fc-4a5c-bed3-92c49491adca

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.HoloLog
namespace GlobalTheory.HoloLog
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Set F} (hV : IsOpen V) {h f : F → ℂ} (hh : DifferentiableOn ℂ h V)
    (h0 : ∀ x ∈ V, h x ≠ 0) (hf : ContinuousOn f V) (he : ∀ x ∈ V, Complex.exp (f x) = h x)
    {x₀ : F} (hx₀ : x₀ ∈ V) : DifferentiableAt ℂ f x₀ := by
  have hfc : ContinuousAt f x₀ := hf.continuousAt (hV.mem_nhds hx₀)
  have hev : ∀ᶠ x in nhds x₀, x ∈ V ∧ dist (f x) (f x₀) < 1 :=
    Filter.Eventually.and (show ∀ᶠ x in nhds x₀, x ∈ V from hV.mem_nhds hx₀) (Metric.continuousAt_iff'.1 hfc 1 one_pos)
  have hx0 : h x₀ ≠ 0 := h0 x₀ hx₀
  have heq : f =ᶠ[nhds x₀] fun x => f x₀ + Complex.log (h x / h x₀) := by
    filter_upwards [hev] with x hx
    have hsm : ‖f x - f x₀‖ < 1 := by rw [← dist_eq_norm]; exact hx.2
    have him : |(f x - f x₀).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hsm
    have hq : h x / h x₀ = Complex.exp (f x - f x₀) := by
      rw [Complex.exp_sub, he x hx.1, he x₀ hx₀]
    rw [hq, Complex.log_exp]
    · ring
    · have := (abs_lt.1 him).1; linarith [Real.pi_gt_three]
    · have := (abs_lt.1 him).2; linarith [Real.pi_gt_three]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hd : DifferentiableAt ℂ h x₀ := hh.differentiableAt (hV.mem_nhds hx₀)
  have hslit : h x₀ / h x₀ ∈ Complex.slitPlane := by
    rw [div_self hx0]; exact Complex.one_mem_slitPlane
  have hq : DifferentiableAt ℂ (fun x => h x / h x₀) x₀ := by
    simpa only [div_eq_mul_inv] using hd.mul_const (h x₀)⁻¹
  have hl : DifferentiableAt ℂ (Complex.log ∘ fun x => h x / h x₀) x₀ :=
    (Complex.hasStrictDerivAt_log hslit).hasDerivAt.differentiableAt.comp x₀ hq
  exact (differentiableAt_const _).add hl
end GlobalTheory.HoloLog
