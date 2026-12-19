-- Prove2me | solution 1 for DerivativeChainContinuation.second_remainder_bounds
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:53:48.765315+00:00
-- url     : https://prove2.me/submissions/57708cd0-b9b1-4a67-92f3-1697e2974c30

import Mathlib
import Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology Set
namespace DerivativeChainContinuation

theorem holomorphic_real_derivative (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hreal : ∀ x : ℝ,|x| < R → (f (x:ℂ)).im=0) : (deriv f 0).im=0 := by
  have hz : (0:ℂ) ∈ Metric.ball 0 R := by simpa using hR
  have hd := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hI := (hd.hasDerivAt.const_mul Complex.I).real_of_complex
  have he : (fun x : ℝ => (Complex.I*f (x:ℂ)).re) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with x hx
    have hx' : |x| < R := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    simp [Complex.mul_re,hreal x hx']
  have hzero := hI.congr_of_eventuallyEq he.symm
  have hv := hzero.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simpa [Complex.mul_re] using hv

theorem holomorphic_dslope_real (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hreal : ∀ x : ℝ,|x| < R → (f (x:ℂ)).im=0)
    (x : ℝ) (hx : |x| < R) : (dslope f 0 (x:ℂ)).im=0 := by
  by_cases hx0 : x=0
  · subst x
    simpa only [Complex.ofReal_zero,dslope_same] using holomorphic_real_derivative f R hR hf hreal
  · rw [dslope_of_ne f (by exact_mod_cast hx0)]
    have hf0 : (f 0).im=0 := by simpa using hreal 0 (by simpa using hR)
    simp [slope_def_field,hreal x hx,hf0,Complex.div_im]
end DerivativeChainContinuation

theorem solution (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ t : ℂ,‖t‖ < R → ‖f t‖ ≤ M)
    (hreal : ∀ x : ℝ,|x| < R → (f (x:ℂ)).im=0) :
    DifferentiableOn ℂ (secondHolomorphicRemainder f) (Metric.ball 0 R) ∧
      (∀ t : ℂ,‖t‖ < R → ‖secondHolomorphicRemainder f t‖ ≤ 4*M/R^2) ∧
      (∀ x : ℝ,|x| < R → (secondHolomorphicRemainder f (x:ℂ)).im=0) := by
  have hz : (0:ℂ) ∈ Metric.ball 0 R := by simpa using hR
  have hm : MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) (2*M)) := by
    intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hbt := hb t (by simpa using ht)
    have hb0 := hb 0 (by simpa using hR)
    have hh := norm_sub_le (f t) (f 0)
    linarith
  have hd1 : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 R) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0:ℂ) hR)).mpr hf
  have hb1 (t : ℂ) (ht : t ∈ Metric.ball 0 R) : ‖dslope f 0 t‖ ≤ 2*M/R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hf hm ht
  have hm1 : MapsTo (dslope f 0) (Metric.ball 0 R) (Metric.closedBall (dslope f 0 0) (4*M/R)) := by
    intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hh := norm_sub_le (dslope f 0 t) (dslope f 0 0)
    have h1 := hb1 t ht
    have h0 := hb1 0 hz
    calc
      _ ≤ 2*M/R+2*M/R := hh.trans (add_le_add h1 h0)
      _ = 4*M/R := by ring
  refine ⟨(Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0:ℂ) hR)).mpr hd1,?_,?_⟩
  · intro t ht
    have hh := Complex.norm_dslope_le_div_of_mapsTo_ball hd1 hm1 (show t ∈ Metric.ball 0 R by simpa using ht)
    change ‖dslope (dslope f 0) 0 t‖ ≤ _
    convert hh using 1 <;> ring
  · intro x hx
    exact holomorphic_dslope_real (dslope f 0) R hR hd1
      (fun y hy => holomorphic_dslope_real f R hR hf hreal y hy) x hx
