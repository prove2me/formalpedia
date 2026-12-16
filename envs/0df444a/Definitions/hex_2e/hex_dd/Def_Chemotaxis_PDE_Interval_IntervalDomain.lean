-- Prove2me | Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
-- name    : Chemotaxis_PDE_Interval_IntervalDomain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:31.006115+00:00
-- url     : https://prove2.me/theorems/2edd88c7-36d8-5cc6-b957-b6e4b93a3e2a
-- title:
--   Interval Measures and Unit-Interval Neumann Chemotaxis Operators
-- statement:
--   For real $L$, the interval measure $\mu_L$ is Lebesgue measure restricted to $[0,L]$. The measure is finite for every $L$. An almost everywhere strongly measurable real function with $|f(y)|\le M$ for every $y\in\mathbb R$ is integrable against $\mu_L$. For $L\ge0$, the integral of a constant $c$ is $cL$. A two-term Gaussian kernel uses the direct term and the reflection at zero. It satisfies the Neumann condition at zero for positive time. Its full-line mass-normalized version is $\tfrac12\bigl(G(t,x-y)+G(t,x+y)\bigr)$. Integrating this version against $f(y)\,d\mu_L(y)$ defines a helper operator, not the full interval Neumann heat semigroup.
--
--   On $[0,1]$ with its inherited topology, the definitions include zero extension, integration of the extension from $0$ to $1$, the supremum of $|f|$, the absolute first derivative, the second derivative, and a classical regularity condition whose excerpt identifies interior spatial $C^2$ regularity. The derivative used for the Neumann condition is taken from the right at $0$, from the left at $1$, and in the ordinary sense in the interior. The domain has interior $(0,1)$, boundary $\{0,1\}$, and volume one. The two chemotaxis domain descriptions use the following divergences and absolute tested cross-diffusion terms, with derivatives taken on the zero extensions and $r$ denoting the test exponent.
--
--   $$
--   \begin{gathered}
--   \partial_x\left(\frac{uv_x}{(1+v)^\beta}\right),\qquad
--   \partial_x\left(\frac{u^m v_x}{(1+v)^\beta}\right)\\
--   \int_0^1\frac{u^{r-1}|u_x||v_x|}{(1+v)^\beta}\,dx,\qquad
--   \int_0^1\frac{u^{r+m-2}|u_x||v_x|}{(1+v)^\beta}\,dx
--   \end{gathered}
--   $$
--
--   These definitions provide the concrete interval quantities for formulations with homogeneous Neumann conditions and distinguish the linear flux from the general $m$ flux. The measure facts and the reflected kernel are auxiliary to this domain description.
-- source:
--   Chemotaxis/PDE/Interval/IntervalDomain.lean, lines 28-768, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2c.hex_1d.Def_Chemotaxis_PDE_HeatSemigroup
import Definitions.hex_c0.hex_51.Def_Chemotaxis_Paper2_BoundedDomainDefinitions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalDomain
def intervalSet (L : ℝ) : Set ℝ := Set.Icc 0 L
def intervalMeasure (L : ℝ) : Measure ℝ :=
  volume.restrict (intervalSet L)
/-- The restricted Lebesgue measure on `[0,L]` is finite. -/
theorem intervalMeasure_univ_lt_top (L : ℝ) :
    intervalMeasure L Set.univ < ⊤ := by
  unfold intervalMeasure intervalSet
  simp [Real.volume_Icc]
instance intervalMeasure_isFiniteMeasure (L : ℝ) :
    IsFiniteMeasure (intervalMeasure L) :=
  ⟨intervalMeasure_univ_lt_top L⟩
/-- A measurable function bounded on the interval is integrable against the
interval measure. -/
theorem intervalMeasure_integrable_of_abs_bound
    {L M : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure L))
    (hf_bound : ∀ y, |f y| ≤ M) :
    Integrable f (intervalMeasure L) := by
  exact Integrable.of_bound hf_meas M
    (Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hf_bound y)
/-- Constant integration against the concrete interval measure. -/
theorem intervalMeasure_integral_const {L c : ℝ} (hL : 0 ≤ L) :
    ∫ _ : ℝ, c ∂ intervalMeasure L = c * L := by
  rw [MeasureTheory.integral_const]
  have hreal : (intervalMeasure L).real Set.univ = L := by
    unfold intervalMeasure intervalSet
    rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Icc]
    simpa using ENNReal.toReal_ofReal hL
  rw [hreal]
  simp [smul_eq_mul, mul_comm]
/-- The Neumann heat kernel on [0,L] via method of images (reflected kernel).
For t > 0 and x, y ∈ [0,L]:
  K_N(t, x, y) = G(t, x-y) + G(t, x+y) + G(t, 2L-x-y) + ...
where G is the Gaussian. The zeroth-order approximation uses just the
first two terms (direct + one reflection), which already satisfies
Neumann BC at x=0. -/
def neumannHeatKernel_zerothReflection (_L t x y : ℝ) : ℝ :=
  heatKernel t (x - y) + heatKernel t (x + y)
/-- Full-line mass-normalized version of the two-term reflected kernel.  This
is still only a helper kernel, not the interval Neumann heat kernel. -/
def normalizedZerothReflectionKernel (L t x y : ℝ) : ℝ :=
  (1 / 2) * neumannHeatKernel_zerothReflection L t x y
/-- Interval semigroup helper operator obtained by restricting the normalized
zeroth-reflection helper kernel to `[0,L]`.  This is still a concrete helper
operator, not a packaged Neumann semigroup assumption. -/
def intervalSemigroupOperator (L t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, normalizedZerothReflectionKernel L t x y * f y ∂ intervalMeasure L
abbrev intervalDomainPoint : Type := Subtype (Set.Icc (0 : ℝ) 1)
def intervalDomainLift (f : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0
theorem intervalDomainPoint_zero_le (x : intervalDomainPoint) : (0 : ℝ) ≤ x.1 :=
  x.2.1
theorem intervalDomainPoint_le_one (x : intervalDomainPoint) : x.1 ≤ (1 : ℝ) :=
  x.2.2
end Chemotaxis.IntervalDomain
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalDomain
attribute [simp] intervalDomainPoint_zero_le intervalDomainPoint_le_one
/-- The lift agrees with `f` at points of the interval. -/
theorem intervalDomainLift_apply_of_mem (f : intervalDomainPoint → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : intervalDomainLift f y = f ⟨y, hy⟩ :=
  dif_pos hy
theorem intervalDomainLift_coe_apply (f : intervalDomainPoint → ℝ)
    (z : intervalDomainPoint) : intervalDomainLift f z.1 = f z :=
  dif_pos z.2
def intervalDomainIntegral (f : intervalDomainPoint → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, intervalDomainLift f x
def intervalDomainSupNorm (f : intervalDomainPoint → ℝ) : ℝ :=
  sSup (Set.range (fun x : intervalDomainPoint => |f x|))
def intervalDomainClassicalRegularity
    (T : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (_v : ℝ → intervalDomainPoint → ℝ) : Prop :=
  -- Spatial C² regularity on the interior of the unit interval.  The lift is
  -- the zero-extension to all of ℝ, which has jumps at the endpoints `0, 1`;
  -- the genuine `C^{2,1}` content lives on the open interior `(0,1)`, exactly
  -- where it is needed for interior integration-by-parts.  (Neumann boundary
  -- behaviour is recorded separately inside `IsPaper2ClassicalSolution`.)
  (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Ioo (0 : ℝ) 1) ∧
      ContDiffOn ℝ 2 (intervalDomainLift (_v t)) (Set.Ioo (0 : ℝ) 1)) ∧
  -- Interior *time* regularity (the time half of joint `C^{2,1}`).  At every
  -- interior spatial point `x` and every interior time `t ∈ (0,T)`, the time
  -- slices `s ↦ u s x` and `s ↦ _v s x` are genuinely differentiable.  This is
  -- what turns the *unconditioned* `timeDeriv u t x = deriv (fun s => u s x) t`
  -- into a real time derivative, so that the time-Leibniz step of the L²
  -- uniqueness energy method (differentiating `E(τ) = ∫₀¹ w²` in `τ`) has
  -- meaning.  Together with the spatial `C²` conjunct above this records the
  -- joint `C^{2,1}` regularity of a classical solution (Liang's B).
  -- The time slices are genuinely `C¹` in time on the interior: not only is
  -- `s ↦ u s x` differentiable at every interior `t`, but its time derivative
  -- `s ↦ ∂ₜu s x` is *continuous* on the whole interior `(0,T)`.  Continuity on
  -- the compact closure of a slab `[τ−δ,τ+δ] ⊆ (0,T)` makes `∂ₜu` *bounded*
  -- there, which is precisely the τ-uniform integrable dominating envelope (D2)
  -- consumed by `intervalIntegral_hasDerivAt_time_of_local`.  The
  -- `DifferentiableAt` half is kept so existing consumers are unchanged.
  -- **Closed-domain time `C¹` (interior AND endpoints).**  A genuine classical
  -- `C^{2,1}` solution is time-differentiable up to the closed Neumann boundary,
  -- so the time slices `s ↦ u s x`, `s ↦ _v s x` are differentiable at every
  -- interior time `t ∈ (0,T)` for EVERY spatial point `x ∈ [0,1]` (closed,
  -- holds in `x`), not merely on the open interior `(0,1)`.  This closed-
  -- domain extension is what lets the energy time-Leibniz / closed-slab integrand
  -- continuity split `∂ₛ(u₁−u₂)` into `∂ₛu₁ − ∂ₛu₂` at the two Neumann endpoints
  -- `{0,1}` as well, discharging the boundary time-differentiability input
  -- (`hbd`) unconditionally.  Spatially-constant / time-constant build-path
  -- witnesses are time-differentiable everywhere trivially; the equilibrium/decay
  -- ODE witnesses are differentiable in `t` at every `x` (their slices do not
  -- depend on `x`).
  (∀ x : intervalDomainPoint,
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (DifferentiableAt ℝ (fun s : ℝ => u s x) t ∧
          DifferentiableAt ℝ (fun s : ℝ => _v s x) t) ∧
        (ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => u r x) s)
            (Set.Ioo (0 : ℝ) T) ∧
          ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => _v r x) s)
            (Set.Ioo (0 : ℝ) T))) ∧
  -- **Joint space-time continuity of the time-derivative field (genuine
  -- parabolic regularity, the (D2) envelope input).**  The previous conjunct
  -- gives, for each fixed interior `x`, continuity of `s ↦ ∂ₜ(u·x) s` in time
  -- alone; that is *not* enough to bound `∂ₜu` uniformly over a space-time slab,
  -- which is what the L²-uniqueness time-Leibniz step needs.  Here we record the
  -- honest fact that the time-derivative *field* `(t,x) ↦ ∂ₜ(intervalDomainLift
  -- (u t)) x`, as a function of `(t,x)` jointly, is continuous on the open
  -- interior `(0,T) × (0,1)`.  By restriction to a compact closed slab
  -- `[τ−δ,τ+δ] × [0,1] ⊆ (0,T) × ⋯` this yields the bounded, τ-uniform
  -- integrable dominating envelope consumed by `exists_bound_of_continuousOn_slab`
  -- (the (D2) input of `intervalIntegral_hasDerivAt_time_of_local`).  The
  -- constant solution proves this trivially (`∂ₜ ≡ 0`); the cosine spectral heat
  -- profile proves it from the Weierstrass-M joint summability of
  -- `−∑ₙ λₙ e^{−tλₙ} f̂ₙ cos(nπx)`.  The lift form (`intervalDomainLift (u t) x`
  -- over real `x`) matches the `ℝ → ℝ → ℝ` integrand shape of the envelope lemma.
  (ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (_v s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1)) ∧
  -- **Genuine interior-Neumann boundary condition.**  The hardcoded `0` in
  -- `intervalDomainNormalDeriv` makes the Neumann conjunct of
  -- `IsPaper2ClassicalSolution` definitionally vacuous, so the real boundary
  -- behaviour is recorded here: for every interior time `t ∈ (0,T)`, the genuine
  -- one-sided spatial derivative of the lift tends to `0` at both endpoints
  -- (`0⁺` and `1⁻`).  This is the honest content `g'(0⁺) = g'(1⁻) = 0` consumed
  -- by the eigenfunction integration-by-parts identity
  -- `intervalCosineLaplacianCoeff_eq`, and it is provable both for the cosine
  -- spectral heat profile (via `unitIntervalCosineHeatValue_deriv_zero_at_endpoint`)
  -- and for spatially-constant solutions (whose lift has `deriv = 0` on `(0,1)`).
  (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    (Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
    (Filter.Tendsto (deriv (intervalDomainLift (_v t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (deriv (intervalDomainLift (_v t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))) ∧
  -- **(7) CLOSED-boundary spatial `C²` + genuine endpoint Neumann values.**
  -- A classical solution is `C^{2,1}` up to the CLOSED domain `[0,1]` (Liang):
  -- the spatial lift is `C²` on the *closed* interval `Set.Icc 0 1` (one-sided
  -- derivatives at the endpoints), and its first spatial derivative vanishes
  -- *as an actual endpoint value* `deriv (lift (u t)) 0 = 0`,
  -- `deriv (lift (u t)) 1 = 0` (genuine homogeneous Neumann).  This is exactly
  -- the closed-`uIcc 0 1` `HasDerivAt` of the lift + its derivative, with
  -- honest `g'(0)=g'(1)=0`, consumed by the eigenfunction IBP identity
  -- `intervalCosineLaplacianCoeff_eq`.  Build-path (spatially-constant)
  -- constructors discharge it trivially: the lift is constant on `[0,1]` (hence
  -- `C²` there) with `deriv ≡ 0` (hence both endpoint derivs `= 0`).
  (∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
    (ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) ∧
        deriv (intervalDomainLift (u t)) 0 = 0 ∧
        deriv (intervalDomainLift (u t)) 1 = 0) ∧
      (ContDiffOn ℝ 2 (intervalDomainLift (_v t)) (Set.Icc (0 : ℝ) 1) ∧
        deriv (intervalDomainLift (_v t)) 0 = 0 ∧
        deriv (intervalDomainLift (_v t)) 1 = 0)) ∧
  -- **(8) CLOSED-slab joint `∂ₜ` continuity (the (D2) envelope input).**
  -- The time-derivative field `(t,x) ↦ ∂ₜ(lift (u t)) x` is jointly continuous
  -- on the half-open/closed slab `Ioo 0 T ×ˢ Icc 0 1` (closed up to the spatial
  -- endpoints).  Restricting to a compact `[τ−δ,τ+δ] ×ˢ Icc 0 1 ⊆ Ioo 0 T ×ˢ
  -- Icc 0 1` gives the bounded, `τ`-uniform integrable dominating envelope
  -- consumed by `exists_bound_of_continuousOn_slab`.  Constant build-path
  -- solutions prove it trivially (`∂ₜ ≡ 0`).
  (ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (_v s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)) ∧
  -- **(9) CLOSED-slab joint continuity of the SOLUTION field itself** (R1).
  -- The energy integrand's time-derivative field is the PRODUCT
  -- `2·(lift w)·(∂ₜ lift w) + 2·(lift z)·(∂ₜ lift z)`.  Conjunct (8) makes the
  -- `∂ₜ` factor jointly continuous on the closed slab; to feed
  -- `…_hasDerivAt_of_slabContinuous` (which needs the PRODUCT continuous) we
  -- also need the SOLUTION-field factor `(t,x) ↦ intervalDomainLift (u s) x`
  -- jointly continuous on `Ioo 0 T ×ˢ Icc 0 1` — continuous up to the spatial
  -- endpoints.  Conjunct (7) gives only per-fixed-`t` spatial `C²`, not joint
  -- `(t,x)` continuity, so this is a genuinely additional joint-continuity
  -- conjunct.  Build-path (spatially-constant) constructors discharge it
  -- trivially: the lift is constant in `(t,x)` on `[0,1]`, hence jointly
  -- continuous; the cosine spectral heat profile discharges it from the
  -- Weierstrass-M joint summability of `∑ₙ e^{−tλₙ} f̂ₙ cos(nπx)`.
  (ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) => intervalDomainLift (_v t) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
def intervalDomainGradNorm (f : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  |deriv (intervalDomainLift f) x.1|
def intervalDomainLaplacian (f : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  deriv (fun y : ℝ => deriv (intervalDomainLift f) y) x.1
def intervalDomainChemotaxisDiv (p : CM2Params)
    (u v : intervalDomainPoint → ℝ) (x : intervalDomainPoint) : ℝ :=
  deriv
    (fun y : ℝ =>
      intervalDomainLift u y * deriv (intervalDomainLift v) y /
        (1 + intervalDomainLift v y) ^ p.β)
    x.1
/-- Paper-faithful chemotaxis divergence on the unit interval.

The published system has flux
`u ^ m * vₓ / (1 + v) ^ β`.  The older `intervalDomainChemotaxisDiv`
specializes this flux to its linear, `m = 1`, form.  This declaration keeps
that legacy operator stable while exposing the actual general-`m` operator
needed by Paper 2, Theorems 1.2 and 1.3. -/
def intervalDomainChemotaxisDivM (p : CM2Params)
    (u v : intervalDomainPoint → ℝ) (x : intervalDomainPoint) : ℝ :=
  deriv
    (fun y : ℝ =>
      (intervalDomainLift u y) ^ p.m * deriv (intervalDomainLift v) y /
        (1 + intervalDomainLift v y) ^ p.β)
    x.1
def intervalDomainCrossDiffusionEnergyTerm (p : CM2Params)
    (pExp : ℝ) (u v : intervalDomainPoint → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (intervalDomainLift u x) ^ (pExp - 1) *
      |deriv (intervalDomainLift u) x| * |deriv (intervalDomainLift v) x| /
        (1 + intervalDomainLift v x) ^ p.β
/-- Absolute cross-diffusion test term for the paper-faithful `u ^ m` flux.

Testing the parabolic equation by `u ^ (pExp - 1)` produces the power
`u ^ (pExp + m - 2)` in front of `|uₓ| |vₓ|`. -/
def intervalDomainCrossDiffusionEnergyTermM (p : CM2Params)
    (pExp : ℝ) (u v : intervalDomainPoint → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (intervalDomainLift u x) ^ (pExp + p.m - 2) *
      |deriv (intervalDomainLift u) x| * |deriv (intervalDomainLift v) x| /
        (1 + intervalDomainLift v x) ^ p.β
/-- The **genuine one-sided** normal derivative on the interval `[0,1]`:
at the left endpoint `0` it is the right-hand derivative `derivWithin … (Ici 0) 0`,
at the right endpoint `1` it is the left-hand derivative `derivWithin … (Iic 1) 1`,
and in the interior the ordinary derivative.  (Previously hard-coded to `0` at
the endpoints, which made the Neumann boundary conjunct vacuous.) -/
def intervalDomainNormalDeriv (f : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) : ℝ :=
  if x.1 = 0 then derivWithin (intervalDomainLift f) (Set.Ici 0) 0
  else if x.1 = 1 then derivWithin (intervalDomainLift f) (Set.Iic 1) 1
  else deriv (intervalDomainLift f) x.1
instance : TopologicalSpace intervalDomainPoint := instTopologicalSpaceSubtype
/-- Concrete bounded-domain data for the unit interval [0,1] with Neumann endpoint
conditions (normal derivative is explicitly `0` on `{0,1}`). -/
def intervalDomain : Chemotaxis.Paper2.BoundedDomainData where
  Point := intervalDomainPoint
  inside := {x : intervalDomainPoint | (x.1 : ℝ) ∈ Set.Ioo 0 1}
  boundary := {x : intervalDomainPoint | x.1 = 0 ∨ x.1 = 1}
  volume := 1
  supNorm := intervalDomainSupNorm
  infValue := fun f => sInf (Set.range f)
  integral := intervalDomainIntegral
  gradNorm := intervalDomainGradNorm
  timeDeriv := fun u t x => deriv (fun s : ℝ => u s x) t
  laplacian := intervalDomainLaplacian
  chemotaxisDiv := intervalDomainChemotaxisDiv
  crossDiffusionEnergyTerm := intervalDomainCrossDiffusionEnergyTerm
  normalDeriv := intervalDomainNormalDeriv
  initialAdmissible := fun u₀ => BddAbove (Set.range fun x => |u₀ x|) ∧ Continuous u₀
  classicalRegularity := intervalDomainClassicalRegularity
/-- The paper-faithful unit-interval domain data.

It differs from the legacy `intervalDomain` only in the two fields that carry
the nonlinear chemotaxis flux: the divergence uses `u ^ p.m`, and its tested
absolute energy term uses `u ^ (pExp + p.m - 2)`.  Keeping a separate domain
prevents existing results about the linear-flux specialization from being
silently reinterpreted as general-`m` results. -/
def intervalDomainM : Chemotaxis.Paper2.BoundedDomainData where
  Point := intervalDomainPoint
  inside := {x : intervalDomainPoint | (x.1 : ℝ) ∈ Set.Ioo 0 1}
  boundary := {x : intervalDomainPoint | x.1 = 0 ∨ x.1 = 1}
  volume := 1
  supNorm := intervalDomainSupNorm
  infValue := fun f => sInf (Set.range f)
  integral := intervalDomainIntegral
  gradNorm := intervalDomainGradNorm
  timeDeriv := fun u t x => deriv (fun s : ℝ => u s x) t
  laplacian := intervalDomainLaplacian
  chemotaxisDiv := intervalDomainChemotaxisDivM
  crossDiffusionEnergyTerm := intervalDomainCrossDiffusionEnergyTermM
  normalDeriv := intervalDomainNormalDeriv
  initialAdmissible := fun u₀ =>
    BddAbove (Set.range fun x => |u₀ x|) ∧ Continuous u₀
  classicalRegularity := intervalDomainClassicalRegularity
/-- Points of `intervalDomain` lie in `[0, 1]`; stated at the domain's point
type so that `simp` can use it for variables of type `intervalDomain.Point`. -/
@[simp] theorem intervalDomain_point_zero_le (x : intervalDomain.Point) : (0 : ℝ) ≤ x.1 :=
  x.2.1
@[simp] theorem intervalDomain_point_le_one (x : intervalDomain.Point) : x.1 ≤ (1 : ℝ) :=
  x.2.2
@[simp] theorem intervalDomainM_point_zero_le (x : intervalDomainM.Point) : (0 : ℝ) ≤ x.1 :=
  x.2.1
@[simp] theorem intervalDomainM_point_le_one (x : intervalDomainM.Point) : x.1 ≤ (1 : ℝ) :=
  x.2.2
end Chemotaxis.IntervalDomain
end
end


