-- Prove2me | Definitions.hex_c0.hex_49.Def_RobustTrust_Extensions
-- name    : RobustTrust_Extensions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:39.603591+00:00
-- url     : https://prove2.me/theorems/c04959f6-8080-5314-ad36-dc237a1d882b
-- title:
--   Appendix B: posterior-type problems, Assumption 1 (B.1); v, L, G, α̂, Assumption 2 (B.2.1); ball trust regions, equation (30), the spherical setting, radial Bregman distance (B.2.2)
-- statement:
--   B.1: the problem with finite $A$, type-independent $u(a,\omega)$, $\Theta=\Delta(\Omega)$ and $f(d\theta\mid\omega)=(\theta(\omega)/\mu_0(\omega))\bar f(d\theta)$; Assumption 1. B.2.1: $v(\mu)=E_\mu[u(a_2,\omega)]$, $L=\int\max(0,-v)d\tau$, $G=\int\max(0,v)d\tau$ (the integrals (27) against $\hat\tau$), $\hat\alpha=\max\{L,G\}/(L+G)$; Assumption 2. B.2.2: the ball $\{\|\mu-\mu_0\|\le r\}$ (Euclidean norm), equation (30), the spherical setting ($U(\mu)=\tilde U(\|\mu-\mu_0\|)$ with $\tilde U$ even, $C^2$, $\tilde U''>0$; $\tau$ invariant under rotations of the hyperplane parallel to the simplex, $\|s-\mu_0\|$ with density $\tau(r)$ on $[0,r_0]$, ball inside the simplex), and $D_U(\mu,\mu')=\tilde U(\|\mu\|)-\tilde U(\|\mu'\|)-\nabla U(\mu')\cdot(\mu-\mu')$ for $U=\tilde U\circ\|\cdot\|$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Appendix B, pp. 67–75 (PDF 68–76), eqs. (25), (27), (28), (30), Assumptions 1–2

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model

open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

variable {Ω : Type} [Fintype Ω]

/-! ### Appendix B.1: types identified with posteriors -/

/-- The decision problem of Appendix B.1 (arXiv:2602.09490v3, p. 67 (PDF 68)): a finite action
space `A`, a type-independent payoff `u(a, ω)`, and the agent's type `θ` identified with the
posterior it induces under the reference prior `μ₀`, so `Θ = ∆(Ω)`. If `f̄` is the distribution
of `θ` under `μ₀`, Bayes' rule gives `f(dθ | ω) = (θ(ω)/μ₀(ω)) f̄(dθ)` (proof of Lemma 10,
p. 68 (PDF 69)). -/
noncomputable def posteriorTypeProblem (μ₀ : Belief Ω) (A : Type) [MetricSpace A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A] (u : A → Ω → ℝ)
    (fbar : Measure (Belief Ω)) : DecisionProblem Ω where
  Θ := Belief Ω
  A := A
  f := fun ω => fbar.withDensity (fun θ => ENNReal.ofReal (θ.1 ω / μ₀.1 ω))
  u := fun a ω _ => u a ω

/-- Assumption 1 (arXiv:2602.09490v3, Appendix B.1, p. 68 (PDF 69)): any two distinct actions
yield different payoffs in every state, and there are two distinct actions `a₁, a₂` and an
interior belief `μ` with `E_μ[u(a₁, ω)] = E_μ[u(a₂, ω)] > E_μ[u(a, ω)]` for all `a ∉ {a₁, a₂}`. -/
def Assumption1 {A : Type} (u : A → Ω → ℝ) : Prop :=
  (∀ a a' : A, a ≠ a' → ∀ ω, u a ω ≠ u a' ω) ∧
    ∃ a₁ a₂ : A, a₁ ≠ a₂ ∧ ∃ μ : Belief Ω, (∀ ω, 0 < μ.1 ω) ∧
      dot μ.1 (u a₁) = dot μ.1 (u a₂) ∧ ∀ a, a ≠ a₁ → a ≠ a₂ → dot μ.1 (u a) < dot μ.1 (u a₁)

/-! ### Appendix B.2.1: binary action -/

/-- `v(μ) = E_μ[u(a₂, ω)]`, the expected payoff of the second action relative to
`u(a₁, ·) ≡ 0` when the agent has a single type `θ₀` (arXiv:2602.09490v3, Appendix B.2.1, p. 70
(PDF 71)). -/
def actionGain (D : DecisionProblem Ω) (a₂ : D.A) (θ₀ : D.Θ) (μ : Belief Ω) : ℝ :=
  dot μ.1 (fun ω => D.u a₂ ω θ₀)

/-- `L(τ̂) = ∫_{−∞}^0 (−v) τ̂(dv)` (arXiv:2602.09490v3, equation (27), p. 70 (PDF 71)), where `τ̂`
is the law of `v(μ)` under `μ ∼ τ`; written as `∫ max(0, −v(μ)) τ(dμ)`. -/
noncomputable def lossL (τ : Measure (Belief Ω)) (v : Belief Ω → ℝ) : ℝ :=
  ∫ s, max 0 (-(v s)) ∂τ

/-- `G(τ̂) = ∫_0^{+∞} v τ̂(dv)` (arXiv:2602.09490v3, equation (27), p. 70 (PDF 71)); written as
`∫ max(0, v(μ)) τ(dμ)`. -/
noncomputable def gainG (τ : Measure (Belief Ω)) (v : Belief Ω → ℝ) : ℝ :=
  ∫ s, max 0 (v s) ∂τ

/-- `α̂(τ̂) = max{L(τ̂), G(τ̂)} / (L(τ̂) + G(τ̂))` (arXiv:2602.09490v3, equation (28), p. 70
(PDF 71)). -/
noncomputable def alphaHat (τ : Measure (Belief Ω)) (v : Belief Ω → ℝ) : ℝ :=
  max (lossL τ v) (gainG τ v) / (lossL τ v + gainG τ v)

/-- Assumption 2, generic nondegeneracy (arXiv:2602.09490v3, p. 70 (PDF 71)):
`L(τ̂) > 0`, `G(τ̂) > 0`, `L(τ̂) ≠ G(τ̂)`, `τ({μ : v(μ) = 0}) = 0`. -/
def Assumption2 (τ : Measure (Belief Ω)) (v : Belief Ω → ℝ) : Prop :=
  0 < lossL τ v ∧ 0 < gainG τ v ∧ lossL τ v ≠ gainG τ v ∧ τ {s | v s = 0} = 0

/-! ### Appendix B.2.2: spherical environments -/

/-- A vector of `ℝ^Ω` as a point of Euclidean space (for the Euclidean norm `‖·‖` of
Appendix B.2.2). -/
def toEuc (x : Ω → ℝ) : EuclideanSpace ℝ Ω := WithLp.toLp 2 x

/-- The ball trust region `T = {μ : ‖μ − μ₀‖ ≤ r}` in coordinates centered at the prior
(arXiv:2602.09490v3, Appendix B.2.2, p. 73 (PDF 74)). -/
def ballRegion (μ₀ : Belief Ω) (r : ℝ) : Set (Belief Ω) := {μ | ‖toEuc (μ.1 - μ₀.1)‖ ≤ r}

/-- The radial balancing equation (30) (arXiv:2602.09490v3, p. 74 (PDF 75)) for the radius `r`:
`(2α − 1) ∫_r^{r₀} (s − r) τ(s) ds = (1 − α) (∫_0^r (s + r) τ(s) ds + ∫_r^{r₀} 2r τ(s) ds)`. -/
def eq30 (τr : ℝ → ℝ) (r₀ α r : ℝ) : Prop :=
  (2 * α - 1) * ∫ s in r..r₀, (s - r) * τr s =
    (1 - α) * ((∫ s in (0 : ℝ)..r, (s + r) * τr s) + ∫ s in r..r₀, 2 * r * τr s)

/-- The spherical environment of Appendix B.2.2 (arXiv:2602.09490v3, p. 73 (PDF 74)), in
coordinates centered at the prior `μ₀`: the indirect utility is `U(μ) = Ũ(‖μ − μ₀‖)` (Euclidean
norm) with `Ũ` twice continuously differentiable and `Ũ'' > 0`; the adviser's belief is
symmetrically distributed over the ball `C = {‖μ − μ₀‖ ≤ r₀}` of the affine hull of the simplex,
`C` contained in `∆(Ω)`, with radial density `τ(r)`.

**Formalization Note.** "Symmetrically distributed with radial density `τ(r)`" is read as: the
law of the centered belief `s − μ₀` is invariant under every linear isometry of `ℝ^Ω` fixing
the all-ones vector (the rotations of the hyperplane parallel to the simplex), and `‖s − μ₀‖` has
density `τ(r)` on `[0, r₀]`. `Ũ` is taken as an even `C²` function on `ℝ` (only its values on
`[0, ∞)` enter `U`; evenness encodes `Ũ'(0) = 0`, which differentiability of `U` at the prior
forces). The radial density is measurable (footnote 6: every function is measurable). -/
def IsSphericalSetting (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (μ₀ : Belief Ω)
    (Ut : ℝ → ℝ) (r₀ : ℝ) (τr : ℝ → ℝ) : Prop :=
  D.IsAdmissible ∧ IsAdviserInfo μ₀ τ ∧ 0 < r₀ ∧
    (∀ x : Ω → ℝ, ∑ ω, x ω = 0 → ‖toEuc x‖ ≤ r₀ → ∀ ω, 0 ≤ μ₀.1 ω + x ω) ∧
    Measurable τr ∧ (∀ s ∈ Icc (0 : ℝ) r₀, 0 ≤ τr s) ∧
    τ.map (fun s => ‖toEuc (s.1 - μ₀.1)‖) =
      (volume.restrict (Icc (0 : ℝ) r₀)).withDensity (fun r => ENNReal.ofReal (τr r)) ∧
    (∀ Q : EuclideanSpace ℝ Ω ≃ₗᵢ[ℝ] EuclideanSpace ℝ Ω, Q (toEuc (fun _ => 1)) = toEuc (fun _ => 1) →
      (τ.map (fun s => toEuc (s.1 - μ₀.1))).map Q = τ.map (fun s => toEuc (s.1 - μ₀.1))) ∧
    ContDiff ℝ 2 Ut ∧ (∀ r, Ut (-r) = Ut r) ∧ (∀ r, 0 ≤ r → 0 < deriv (deriv Ut) r) ∧
    ∀ μ : Belief Ω, indirectU D μ = Ut ‖toEuc (μ.1 - μ₀.1)‖

/-- The Bregman distance `D_U(μ, μ') = U(μ) − U(μ') − ∇U(μ') · (μ − μ')` of the radial function
`U(μ) = Ũ(‖μ‖)` on a real inner product space (arXiv:2602.09490v3, equation (5), p. 17, and
Lemma 11, p. 75 (PDF 18, 76)). -/
noncomputable def radialBregman {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Ut : ℝ → ℝ) (μ μ' : E) : ℝ :=
  Ut ‖μ‖ - Ut ‖μ'‖ - inner ℝ (gradient (fun x : E => Ut ‖x‖) μ') (μ - μ')

end RobustTrust


