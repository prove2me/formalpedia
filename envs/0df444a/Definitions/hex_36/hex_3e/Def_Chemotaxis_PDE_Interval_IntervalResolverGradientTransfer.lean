-- Prove2me | Definitions.hex_36.hex_3e.Def_Chemotaxis_PDE_Interval_IntervalResolverGradientTransfer
-- name    : Chemotaxis_PDE_Interval_IntervalResolverGradientTransfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:05.696031+00:00
-- url     : https://prove2.me/theorems/363e650d-189d-5b12-9ffa-1d4159e1569d
-- title:
--   Termwise differentiation of the Neumann resolvent
-- statement:
--   Let $\lambda_k=(k\pi)^2$ be the Neumann eigenvalues on $[0,1]$, let $a_k$ and $v_k$ denote the real parts of the source and resolvent coefficients, respectively, and let $\mu>0$ be the resolvent parameter. The coefficient identity is $v_k=a_k/(\mu+\lambda_k)$. At each point of $[0,1]$ the resolvent and its gradient field are given by the cosine and sine series with coefficients $v_k$. For any real sequence $(c_k)_{k\ge0}$, the auxiliary single-mode identities are
--   $$
--   \frac{d}{dy}\bigl(c_k\cos(k\pi y)\bigr)=-c_k k\pi\sin(k\pi y),\qquad \frac{d}{dy}\bigl(-c_k k\pi\sin(k\pi y)\bigr)=-c_k(k\pi)^2\cos(k\pi y).
--   $$
--   If $\sum_{k\ge0}|c_k|k\pi<\infty$, the cosine series is differentiable at every real $y$ with derivative given by the sine series above. If $\sum_{k\ge0}|c_k|(k\pi)^2<\infty$, that sine series is differentiable at every real $y$ with derivative given by the second-derivative cosine series above. Applied to $(v_k)$, the first statement identifies the derivative of the real-coordinate resolvent series with the gradient series. The second identifies the derivative of the real-coordinate gradient series and gives its $C^1$ regularity. If there is a constant $C$ such that $|a_k|\le C/(k\pi)^2$ for every $k\ge1$, both weighted sums for $(v_k)$ are finite.
--
--   These facts provide separate summability criteria for identifying the first and second spatial derivatives of the Neumann resolvent by their mode expansions.
-- source:
--   Chemotaxis/PDE/Interval/IntervalResolverGradientTransfer.lean, lines 57-401, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_18.Def_Chemotaxis_PDE_Interval_IntervalNeumannEllipticResolverR
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverGradientTransfer
noncomputable section
/-- `y ↦ c · cos(kπ y)` has derivative `c · (−kπ · sin(kπ y))` at every `y`. -/
theorem cosineTerm_hasDerivAt (c : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => c * Real.cos ((k : ℝ) * Real.pi * z))
      (c * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * y))) y := by
  have hlin : HasDerivAt (fun z : ℝ => (k : ℝ) * Real.pi * z) ((k : ℝ) * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul ((k : ℝ) * Real.pi)
  have hcos : HasDerivAt (fun z : ℝ => Real.cos ((k : ℝ) * Real.pi * z))
      (-Real.sin ((k : ℝ) * Real.pi * y) * ((k : ℝ) * Real.pi)) y :=
    (Real.hasDerivAt_cos _).comp y hlin
  have h := hcos.const_mul c
  refine h.congr_deriv ?_
  ring
/-- **General termwise-differentiation bridge.**  For a real coefficient sequence
`c` whose derivative-term magnitudes `|c k| · kπ` are summable, the cosine series
`y ↦ ∑' k, c k · cos(kπ y)` is differentiable with derivative the termwise series
`∑' k, c k · (−kπ · sin(kπ y))`. -/
theorem cosineSeries_hasDerivAt_of_gradSummable
    {c : ℕ → ℝ}
    (hmaj : Summable fun k : ℕ => |c k| * ((k : ℝ) * Real.pi))
    (y : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∑' k : ℕ, c k * Real.cos ((k : ℝ) * Real.pi * z))
      (∑' k : ℕ, c k * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * y))) y := by
  -- Majorant `u k = |c k|·kπ`.
  set u : ℕ → ℝ := fun k => |c k| * ((k : ℝ) * Real.pi) with hu
  -- The value series at `y₀ = 0` is `∑ c k` (cos 0 = 1); it is dominated by the
  -- majorant up to the `k = 0` term, hence summable.
  have hg0 : Summable fun k : ℕ => c k * Real.cos ((k : ℝ) * Real.pi * (0 : ℝ)) := by
    have heq : (fun k : ℕ => c k * Real.cos ((k : ℝ) * Real.pi * (0 : ℝ)))
        = fun k => c k := by
      funext k; simp
    rw [heq]
    -- `|c k| ≤ |c k|·kπ` for `k ≥ 1`; the majorant `hmaj` is summable, so `c` is.
    -- Drop the `k = 0` term and compare.
    rw [← summable_nat_add_iff 1]
    have hmaj1 : Summable fun k : ℕ => u (k + 1) :=
      (summable_nat_add_iff (f := u) 1).2 hmaj
    refine Summable.of_norm_bounded (hmaj1) ?_
    intro k
    rw [Real.norm_eq_abs, hu]
    -- `|c (k+1)| ≤ |c (k+1)| · ((k+1)π)` since `(k+1)π ≥ 1`.
    have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg k
        push_cast; linarith
      have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)
      nlinarith [hk1, hpi]
    calc |c (k + 1)| = |c (k + 1)| * 1 := (mul_one _).symm
      _ ≤ |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * Real.pi) :=
          mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)
  -- Apply the M-test.
  exact hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (u := u)
    (g := fun k z => c k * Real.cos ((k : ℝ) * Real.pi * z))
    (g' := fun k z => c k * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * z)))
    hmaj
    (fun k z => cosineTerm_hasDerivAt (c k) k z)
    (fun k z => by
      rw [Real.norm_eq_abs, hu, abs_mul]
      have hsin : |(-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * z))|
          ≤ (k : ℝ) * Real.pi := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) * Real.pi)]
        calc (k : ℝ) * Real.pi * |Real.sin ((k : ℝ) * Real.pi * z)|
            ≤ (k : ℝ) * Real.pi * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = (k : ℝ) * Real.pi := mul_one _
      exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
    hg0 y
end
end Chemotaxis.IntervalResolverGradientTransfer
end

section
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverGradientTransfer
noncomputable section
open Chemotaxis.PDE
/-- The resolver value as a plain function of the real coordinate `y`:
`intervalNeumannResolverR p u (lift y) = ∑' k, (v̂_k).re · cos(kπ y)`. -/
theorem resolverR_apply_eq (p : CM2Params) (u : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) :
    intervalNeumannResolverR p u x
      = ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
          Real.cos ((k : ℝ) * Real.pi * x.1) := by
  simp only [intervalNeumannResolverR, unitIntervalCosineMode]
/-- The resolver gradient as a plain function of `y`:
`intervalNeumannResolverRGrad p u (lift y) = ∑' k, (v̂_k).re · (−kπ · sin(kπ y))`. -/
theorem resolverRGrad_apply_eq (p : CM2Params) (u : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) :
    intervalNeumannResolverRGrad p u x
      = ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
          (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x.1)) := by
  simp only [intervalNeumannResolverRGrad]
/-- **Termwise-differentiation bridge for the resolver (sub-step b2).**

If the resolver gradient coefficients are `ℓ¹` (`hmaj`: `∑ |(v̂_k).re|·kπ < ∞`),
then for every real coordinate `y` the spatial derivative of the resolver value
function `y ↦ intervalNeumannResolverR p u ⟨y,…⟩` (as a series in `y`) equals the
termwise-differentiated gradient series, i.e. the value of
`intervalNeumannResolverRGrad p u ⟨y,…⟩`.

The hypothesis `hmaj` is the gradient-series absolute summability; it is supplied
by the `C²`-Neumann source decay (sub-step b1) whenever the elliptic source
`ν u^γ` is `C²`-Neumann (then `|(v̂_k).re| ~ 1/k³`, so `|(v̂_k).re|·kπ ~ 1/k²`). -/
theorem resolverR_hasDerivAt_grad
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hmaj : Summable fun k : ℕ =>
      |(intervalNeumannResolverCoeff p u k).re| * ((k : ℝ) * Real.pi))
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun z : ℝ => ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * z))
      (intervalNeumannResolverRGrad p u ⟨y, hy⟩) y := by
  have h := cosineSeries_hasDerivAt_of_gradSummable
    (c := fun k => (intervalNeumannResolverCoeff p u k).re) hmaj y
  have hg := resolverRGrad_apply_eq p u ⟨y, hy⟩
  exact hg ▸ h
/-- The resolver coefficient real part is `(source coeff).re / (μ + λ_k)`. -/
theorem resolverCoeff_re_eq (p : CM2Params) (u : intervalDomainPoint → ℝ) (k : ℕ) :
    (intervalNeumannResolverCoeff p u k).re =
      (intervalNeumannResolverSourceCoeff p u k).re /
        (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) := by
  have hden_pos : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue k :=
    intervalNeumannResolver_denom_pos p k
  have hne : (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) ≠ 0 := ne_of_gt hden_pos
  -- from `(μ+λ)·v̂ = â` (complex), take real parts.
  have hres := intervalNeumannResolverCoeff_elliptic p u k
  have hcast :
      ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
        (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hcast] at hres
  have hre := congrArg Complex.re hres
  rw [Complex.re_ofReal_mul] at hre
  -- hre : (μ+λ) · v̂.re = â.re
  rw [eq_div_iff hne]
  linarith [hre]
/-- **Gradient `ℓ¹` majorant from source-coefficient quadratic decay (b1 ⇒ b2).**

Given a quadratic decay `|(source coeff).re| ≤ C/(kπ)²` of the elliptic source's
cosine coefficients for `k ≥ 1` (this is exactly the output of sub-step b1
`cosineCoeff_decay` applied to the source `ν u^γ`, valid when that source is
`C²`-Neumann), the resolver gradient coefficients `|(v̂_k).re| · kπ` are absolutely
summable.  Indeed for `k ≥ 1`,

  `|(v̂_k).re|·kπ = |(source).re|/(μ+λ_k) · kπ ≤ (C/(kπ)²)/(kπ)² · kπ = (C/π³)·1/k³`,

summable by comparison with `∑ 1/k³`.  This discharges the gradient majorant
hypothesis of `resolverR_hasDerivAt_grad`. -/
theorem resolverGrad_majorant_summable_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, 1 ≤ k →
      |(intervalNeumannResolverSourceCoeff p u k).re| ≤ C / ((k : ℝ) * Real.pi) ^ 2) :
    Summable fun k : ℕ =>
      |(intervalNeumannResolverCoeff p u k).re| * ((k : ℝ) * Real.pi) := by
  classical
  rw [← summable_nat_add_iff 1]
  -- Majorant `(C/π³)·1/(k+1)³`.
  have hmaj : Summable fun k : ℕ => (C / Real.pi ^ 3) * (1 / ((k : ℝ) + 1) ^ 3) := by
    have hp3 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3 := by
      have := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 3) 1).2 this
    exact hp3.mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hmaj
  intro k
  -- Work at index `k+1 ≥ 1`.
  set m : ℕ := k + 1 with hm
  have hm1 : 1 ≤ m := Nat.le_add_left 1 k
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hmpi_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos hmpos Real.pi_pos
  have hden_pos : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue m :=
    intervalNeumannResolver_denom_pos p m
  -- denominator lower bound `(mπ)² ≤ μ+λ_m`.
  have hlam : unitIntervalNeumannSpectrum.eigenvalue m = (m : ℝ) ^ 2 * Real.pi ^ 2 := rfl
  have hdenlow : ((m : ℝ) * Real.pi) ^ 2 ≤ p.μ + unitIntervalNeumannSpectrum.eigenvalue m := by
    rw [hlam]; nlinarith [p.hμ.le, sq_nonneg ((m:ℝ) * Real.pi)]
  -- `(v̂_m).re = (source).re/(μ+λ_m)`, so `|(v̂_m).re|·mπ = |(source).re|·mπ/(μ+λ_m)`.
  rw [resolverCoeff_re_eq, abs_div, abs_of_pos hden_pos]
  -- numerator `|(source).re| ≤ C/(mπ)²`.
  have hnum := hdecay m hm1
  have hmpi_sq_pos : (0 : ℝ) < ((m : ℝ) * Real.pi) ^ 2 := by positivity
  -- `|src|/den · mπ ≤ (C/(mπ)²)/(mπ)² · mπ`.
  have hsrc_nonneg : 0 ≤ |(intervalNeumannResolverSourceCoeff p u m).re| := abs_nonneg _
  -- bound `|src|/den ≤ (C/(mπ)²)/(mπ)²` (numerator up, denominator down).
  have hfrac : |(intervalNeumannResolverSourceCoeff p u m).re| /
        (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
      ≤ (C / ((m : ℝ) * Real.pi) ^ 2) / ((m : ℝ) * Real.pi) ^ 2 := by
    have hden_inv : 1 / (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
        ≤ 1 / ((m : ℝ) * Real.pi) ^ 2 :=
      one_div_le_one_div_of_le hmpi_sq_pos hdenlow
    rw [div_eq_mul_one_div, div_eq_mul_one_div (C / ((m : ℝ) * Real.pi) ^ 2)]
    apply mul_le_mul hnum hden_inv (by positivity) (by positivity)
  have hstep : |(intervalNeumannResolverSourceCoeff p u m).re| /
        (p.μ + unitIntervalNeumannSpectrum.eigenvalue m) * ((m : ℝ) * Real.pi)
      ≤ (C / ((m : ℝ) * Real.pi) ^ 2) / ((m : ℝ) * Real.pi) ^ 2 * ((m : ℝ) * Real.pi) :=
    mul_le_mul_of_nonneg_right hfrac (le_of_lt hmpi_pos)
  refine hstep.trans (le_of_eq ?_)
  -- `(C/(mπ)²)/(mπ)²·mπ = (C/π³)/m³`.  And `m = k+1`.
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hmcast : (m : ℝ) = (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  rw [hmcast]
  have hkne : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
/-- `z ↦ c · (−kπ · sin(kπ z))` has derivative `c · (−(kπ)² · cos(kπ z))`. -/
theorem sineTerm_hasDerivAt (c : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => c * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * z)))
      (c * (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * y))) y := by
  have hlin : HasDerivAt (fun z : ℝ => (k : ℝ) * Real.pi * z) ((k : ℝ) * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul ((k : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun z : ℝ => Real.sin ((k : ℝ) * Real.pi * z))
      (Real.cos ((k : ℝ) * Real.pi * y) * ((k : ℝ) * Real.pi)) y :=
    (Real.hasDerivAt_sin _).comp y hlin
  have h := (hsin.const_mul (-((k : ℝ) * Real.pi))).const_mul c
  refine h.congr_deriv ?_
  ring
/-- **General second-derivative bridge.**  For a real coefficient sequence `c` whose
second-derivative-term magnitudes `|c k| · (kπ)²` are summable, the gradient
(sine) series `z ↦ ∑ c k · (−kπ · sin(kπ z))` is differentiable with derivative the
termwise second-derivative cosine series `∑ c k · (−(kπ)² · cos(kπ z))`. -/
theorem sineSeries_hasDerivAt_of_grad2Summable
    {c : ℕ → ℝ}
    (hmaj : Summable fun k : ℕ => |c k| * ((k : ℝ) * Real.pi) ^ 2)
    (y : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∑' k : ℕ, c k * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * z)))
      (∑' k : ℕ, c k * (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * y))) y := by
  set u : ℕ → ℝ := fun k => |c k| * ((k : ℝ) * Real.pi) ^ 2 with hu
  -- value series at `y₀ = 0` is `∑ c k · (−kπ · sin 0) = ∑ 0 = 0`, trivially summable.
  have hg0 : Summable fun k : ℕ =>
      c k * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * (0 : ℝ))) := by
    have heq : (fun k : ℕ => c k * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * (0 : ℝ))))
        = fun _ => (0 : ℝ) := by
      funext k; simp
    rw [heq]; exact summable_zero
  exact hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (u := u)
    (g := fun k z => c k * (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * z)))
    (g' := fun k z => c k * (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * z)))
    hmaj
    (fun k z => sineTerm_hasDerivAt (c k) k z)
    (fun k z => by
      rw [Real.norm_eq_abs, hu, abs_mul]
      have hcos : |(-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * z))|
          ≤ ((k : ℝ) * Real.pi) ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ) * Real.pi) ^ 2)]
        calc ((k : ℝ) * Real.pi) ^ 2 * |Real.cos ((k : ℝ) * Real.pi * z)|
            ≤ ((k : ℝ) * Real.pi) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = ((k : ℝ) * Real.pi) ^ 2 := mul_one _
      exact mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
    hg0 y
/-- **Second-derivative `ℓ¹` majorant from source-coefficient quadratic decay.**

Given quadratic decay `|(source coeff).re| ≤ C/(kπ)²` of the elliptic source's
cosine coefficients for `k ≥ 1`, the resolver second-derivative coefficients
`|(v̂_k).re| · (kπ)²` are absolutely summable.  Indeed for `k ≥ 1`,

  `|(v̂_k).re|·(kπ)² = |(source).re|/(μ+λ_k)·(kπ)² ≤ (C/(kπ)²)/(kπ)²·(kπ)² = (C/π²)·1/k²`,

summable by comparison with `∑ 1/k²`.  This discharges the second-derivative
majorant hypothesis of `sineSeries_hasDerivAt_of_grad2Summable`. -/
theorem resolverGrad2_majorant_summable_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, 1 ≤ k →
      |(intervalNeumannResolverSourceCoeff p u k).re| ≤ C / ((k : ℝ) * Real.pi) ^ 2) :
    Summable fun k : ℕ =>
      |(intervalNeumannResolverCoeff p u k).re| * ((k : ℝ) * Real.pi) ^ 2 := by
  classical
  rw [← summable_nat_add_iff 1]
  -- Majorant `(C/π²)·1/(k+1)²`.
  have hmaj : Summable fun k : ℕ => (C / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hp2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2 this
    exact hp2.mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hmaj
  intro k
  set m : ℕ := k + 1 with hm
  have hm1 : 1 ≤ m := Nat.le_add_left 1 k
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hmpi_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos hmpos Real.pi_pos
  have hden_pos : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue m :=
    intervalNeumannResolver_denom_pos p m
  have hlam : unitIntervalNeumannSpectrum.eigenvalue m = (m : ℝ) ^ 2 * Real.pi ^ 2 := rfl
  have hdenlow : ((m : ℝ) * Real.pi) ^ 2 ≤ p.μ + unitIntervalNeumannSpectrum.eigenvalue m := by
    rw [hlam]; nlinarith [p.hμ.le, sq_nonneg ((m:ℝ) * Real.pi)]
  rw [resolverCoeff_re_eq, abs_div, abs_of_pos hden_pos]
  have hnum := hdecay m hm1
  have hmpi_sq_pos : (0 : ℝ) < ((m : ℝ) * Real.pi) ^ 2 := by positivity
  -- `|src|/den ≤ (C/(mπ)²)/(mπ)²` (numerator up, denominator down).
  have hfrac : |(intervalNeumannResolverSourceCoeff p u m).re| /
        (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
      ≤ (C / ((m : ℝ) * Real.pi) ^ 2) / ((m : ℝ) * Real.pi) ^ 2 := by
    have hden_inv : 1 / (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
        ≤ 1 / ((m : ℝ) * Real.pi) ^ 2 :=
      one_div_le_one_div_of_le hmpi_sq_pos hdenlow
    rw [div_eq_mul_one_div, div_eq_mul_one_div (C / ((m : ℝ) * Real.pi) ^ 2)]
    apply mul_le_mul hnum hden_inv (by positivity) (by positivity)
  have hstep : |(intervalNeumannResolverSourceCoeff p u m).re| /
        (p.μ + unitIntervalNeumannSpectrum.eigenvalue m) * ((m : ℝ) * Real.pi) ^ 2
      ≤ (C / ((m : ℝ) * Real.pi) ^ 2) / ((m : ℝ) * Real.pi) ^ 2 * ((m : ℝ) * Real.pi) ^ 2 :=
    mul_le_mul_of_nonneg_right hfrac (le_of_lt hmpi_sq_pos)
  refine hstep.trans (le_of_eq ?_)
  -- `(C/(mπ)²)/(mπ)²·(mπ)² = (C/π²)/m²`.  And `m = k+1`.
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hmcast : (m : ℝ) = (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  rw [hmcast]
  have hkne : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
/-- **Second-derivative bridge for the resolver gradient.**

If the resolver second-derivative coefficients are `ℓ¹` (`hmaj`:
`∑ |(v̂_k).re|·(kπ)² < ∞`), then for every real coordinate `y` the spatial
derivative of the resolver *gradient* series `z ↦ resolverGradReal p u z` (as a
series in `z`) equals the termwise second-derivative cosine series.  Hence the
gradient is `C¹` (its derivative is a uniformly-convergent continuous series). -/
theorem resolverGrad_hasDerivAt_grad2
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hmaj : Summable fun k : ℕ =>
      |(intervalNeumannResolverCoeff p u k).re| * ((k : ℝ) * Real.pi) ^ 2)
    (y : ℝ) :
    HasDerivAt
      (fun z : ℝ => ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * z)))
      (∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * y))) y :=
  sineSeries_hasDerivAt_of_grad2Summable
    (c := fun k => (intervalNeumannResolverCoeff p u k).re) hmaj y
end
end Chemotaxis.IntervalResolverGradientTransfer
end


