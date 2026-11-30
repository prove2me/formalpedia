-- Prove2me | solution 1 for Kyprianou.Ch06.realExponentOfNonnegativeExponential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:39:36.239285+00:00
-- url     : https://prove2.me/submissions/426e21b4-23e0-48e3-95f6-3ac48bc039d7

import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Ring
open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Nonnegative real exponential values at all nonnegative times determine a real exponent. -/
theorem solution (z : ℂ)
    (h : ∀ t : NNReal, ∃ r : ℝ, 0 ≤ r ∧
      Complex.exp (-((t:ℝ):ℂ)*z) = (r:ℂ)) :
    z = (z.re:ℂ) := by
  let a := z
  let b : ℂ := (z.re:ℂ)
  have he (t : NNReal) :
      Complex.exp (-((t:ℝ):ℂ)*a) = Complex.exp (-((t:ℝ):ℂ)*b) := by
    obtain ⟨r,hr,heq⟩ := h t
    have hn := congrArg norm heq
    rw [Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hn
    have hr' : (-((t:ℝ):ℂ)*z).re = -(t:ℝ)*z.re := by simp [Complex.mul_re]
    rw [hr'] at hn
    change Complex.exp (-((t:ℝ):ℂ)*z) = Complex.exp (-((t:ℝ):ℂ)*(z.re:ℂ))
    rw [heq,← hn,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  let A : ℂ → ℂ := fun u => Complex.exp (-u*a)
  let B : ℂ → ℂ := fun u => Complex.exp (-u*b)
  have hA (u : ℂ) : HasDerivAt A (Complex.exp (-u*a)*(-a)) u := by
    dsimp [A]
    simpa using (((hasDerivAt_id u).neg.mul_const a).cexp)
  have hB (u : ℂ) : HasDerivAt B (Complex.exp (-u*b)*(-b)) u := by
    dsimp [B]
    simpa using (((hasDerivAt_id u).neg.mul_const b).cexp)
  have hAc : Differentiable ℂ A := fun u => (hA u).differentiableAt
  have hBc : Differentiable ℂ B := fun u => (hB u).differentiableAt
  have hAll := Kyprianou.Ch06.closedRightHalfPlaneIdentity A B
    ⟨fun u _ => (hA u).differentiableAt.differentiableWithinAt,
      hAc.continuous.continuousOn⟩
    ⟨fun u _ => (hB u).differentiableAt.differentiableWithinAt,
      hBc.continuous.continuousOn⟩
    (by
      intro q hq
      simpa [A,B,Real.coe_toNNReal _ hq.le] using he q.toNNReal)
  have hEq : A =ᶠ[nhds (1:ℂ)] B := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by simp)] with u hu
    exact hAll u (le_of_lt hu)
  have hDeriv := ((hA 1).congr_of_eventuallyEq hEq.symm).unique (hB 1)
  have hVal := hAll 1 (by simp)
  change Complex.exp (-(1:ℂ)*a) = Complex.exp (-(1:ℂ)*b) at hVal
  rw [hVal] at hDeriv
  exact neg_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) hDeriv)
