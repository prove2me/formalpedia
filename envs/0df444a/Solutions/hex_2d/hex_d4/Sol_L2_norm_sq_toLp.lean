-- Prove2me | solution 1 for L2_norm_sq_toLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:53:06.761224+00:00
-- url     : https://prove2.me/submissions/6d20fa78-a0db-49c4-92df-3812b2032e6b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {μ : Measure ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have h : ∀ a, ⟪(hf.toLp f : ℂ → ℂ) a, (hf.toLp f : ℂ → ℂ) a⟫_ℂ =
      ((‖(hf.toLp f : ℂ → ℂ) a‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp_rw [h]
  rw [integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
