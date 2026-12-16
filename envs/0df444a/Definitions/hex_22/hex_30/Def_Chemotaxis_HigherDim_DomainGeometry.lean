-- Prove2me | Definitions.hex_22.hex_30.Def_Chemotaxis_HigherDim_DomainGeometry
-- name    : Chemotaxis_HigherDim_DomainGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:38.688658+00:00
-- url     : https://prove2.me/theorems/223067d8-59e1-5ab2-843e-831235333c24
-- title:
--   Differential sign conditions at spatial and temporal minima
-- statement:
--   For a real function continuous at a local minimum $x_0$, the iterated derivative satisfies $(f')'(x_0)\ge0$ under the convention that an undefined derivative is assigned zero. For a scalar function on $\mathbb R^n$ that is twice continuously differentiable at a local minimum $x$, one has $\Delta f(x)\ge0$. If $x_0\in\overline\Omega\setminus\Omega$ for a smooth bounded domain with defining function $\phi$, then $-\nabla\phi(x_0)$ belongs to the positive tangent cone of $\overline\Omega$ at $x_0$. If $g$ has differential $L$ relative to $\overline\Omega$ at $x_0$ and $g(x_0)\le g(y)$ for every $y\in\overline\Omega$, then
--   $$
--   L[\nabla\phi(x_0)]\le0.
--   $$
--   If $t_0>0$, $f'(t_0)$ exists, and $f(t_0)\le f(t)$ for every $t\in[0,t_0]$, then $f'(t_0)\le0$.
--
--   These facts distinguish the spatial second-order sign at an interior minimum, the outward first-order sign at a boundary minimum, and the time derivative sign at a minimum relative to the preceding time interval.
-- source:
--   Chemotaxis/HigherDim/DomainGeometry.lean, lines 23-145, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7e.hex_8c.Def_Chemotaxis_HigherDim_Divergence
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- One-dimensional second-derivative test at a local minimum. -/
lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg'
  have hneg : deriv (deriv f) x₀ < 0 := lt_of_not_ge hneg'
  have hd0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hneg hd0 hc
  have hconst : f =ᶠ[𝓝 x₀] (fun _ => f x₀) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  have hderiv_const : deriv f =ᶠ[𝓝 x₀] deriv (fun _ : ℝ => f x₀) := hconst.deriv
  have hderiv_zero : deriv f =ᶠ[𝓝 x₀] (fun _ : ℝ => (0 : ℝ)) := by
    refine hderiv_const.trans ?_
    filter_upwards with x using deriv_const x _
  have : deriv (deriv f) x₀ = deriv (fun _ : ℝ => (0 : ℝ)) x₀ := hderiv_zero.deriv_eq
  rw [this, deriv_const] at hneg
  exact lt_irrefl 0 hneg
/-- n-dimensional second-derivative test: the Laplacian is nonnegative at a local minimum. -/
lemma laplacian_nonneg_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonneg fun i _ => ?_
  set v := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set h : ℝ → ℝ := fun s => f (x + s • v) with hh
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hminh : IsLocalMin h 0 := by
    have h0 : IsLocalMin f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hmin
    exact IsLocalMin.comp_continuous (g := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have hch : ContinuousAt h 0 := by
    have h0 : ContinuousAt f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hf.continuousAt
    exact ContinuousAt.comp (g := f) (f := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have key := deriv_deriv_nonneg_of_isLocalMin hminh hch
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : deriv h =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ f (x + s • v) v := by
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hev] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hpath s)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [hev'.deriv_eq, h2.deriv] at key
  exact key
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {φ : EuclideanSpace ℝ (Fin n) → ℝ}
/-- The negative boundary gradient belongs to the positive tangent cone of the closure. -/
lemma inward_cone (hΩ : IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) :
    -(gradient φ x₀) ∈ posTangentConeAt (closure Ω) x₀ := by
  set v := gradient φ x₀ with hvdef
  have hφ0 := phi_eq_zero hΩ hx₀ hx₀'
  have hv : v ≠ 0 := hΩ.gradient_ne_zero x₀ hφ0
  have hdiff : DifferentiableAt ℝ φ x₀ := hΩ.smooth.differentiable (by simp) x₀
  have hψ : HasDerivAt (fun t : ℝ => φ (x₀ + t • (-v))) (fderiv ℝ φ x₀ (-v)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x₀ + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x₀
    have hd' : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ => x₀ + t • (-v)) 0) := by
      simp only [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hpath
  have hval : fderiv ℝ φ x₀ (-v) = -‖v‖ ^ 2 := by
    rw [map_neg, hvdef, fderiv_gradient_self]
  have hneg : fderiv ℝ φ x₀ (-v) < 0 := by
    rw [hval]
    have := norm_pos_iff.2 hv
    nlinarith
  have hslope := hψ.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hneg)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
    smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  apply subset_closure
  rw [hΩ.eq_sublevel]
  change φ (x₀ + t • -v) < 0
  by_contra h
  push Not at h
  have := mul_nonneg (inv_nonneg.2 htpos'.le) h
  linarith
/-- A minimum on the closure has nonpositive outward directional derivative. -/
lemma boundary_deriv_nonpos (hΩ : IsSmoothBoundedDomain Ω φ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω)
    (hg : HasFDerivWithinAt g L (closure Ω) x₀) (hmin : ∀ y ∈ closure Ω, g x₀ ≤ g y) :
    L (gradient φ x₀) ≤ 0 := by
  have hm : IsLocalMinOn g (closure Ω) x₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hg (inward_cone hΩ hx₀ hx₀')
  rw [map_neg] at this
  linarith
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- A function with a left-sided minimum at `t₀ > 0` has nonpositive derivative there. -/
lemma deriv_nonpos_of_left_min {f : ℝ → ℝ} {t₀ f' : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f f' t₀) (hmin : ∀ t ∈ Icc 0 t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  have hseg : segment ℝ t₀ 0 ⊆ Icc 0 t₀ :=
    (convex_Icc 0 t₀).segment_subset (right_mem_Icc.2 ht₀.le) (left_mem_Icc.2 ht₀.le)
  have htan := sub_mem_posTangentConeAt_of_segment_subset hseg
  have hm : IsLocalMinOn f (Icc 0 t₀) t₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt htan
  simp at this
  nlinarith
end Chemotaxis.HigherDim
end


