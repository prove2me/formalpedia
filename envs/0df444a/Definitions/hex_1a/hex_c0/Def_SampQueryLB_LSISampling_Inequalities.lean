-- Prove2me | Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
-- name    : SampQueryLB_LSISampling_Inequalities
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T14:52:15.361657+00:00
-- url     : https://prove2.me/theorems/1ac0b722-99e6-52be-8c47-9c01ab9a6c36
-- title:
--   §2.1–§2.2 — $L$-smooth potentials, the log-Sobolev inequality $\mathrm{LSI}(\alpha)$, the Poincaré inequality $\mathrm{PI}(\alpha)$, $M$-warm starts
-- statement:
--   These are the notions of §2.1–§2.2 of the source that the lower bound for log-Sobolev sampling (Theorem 9) is stated with. Points of $\mathbb R^d$ are vectors of the Euclidean space $\mathbb R^d$ with its standard inner product and norm.
--
--   1. **Smoothness (Definition 2.1).** A function $V:\mathbb R^d\to\mathbb R$ is **$L$-smooth** if
--   $$\|\nabla V(x)-\nabla V(y)\|\le L\,\|x-y\|\qquad\text{for all }x,y\in\mathbb R^d .$$
--
--   2. **Potentials (§2.1).** A potential has $\int_{\mathbb R^d}e^{-V(x)}\,dx<\infty$; the predicate `IntegrableGibbs V` says that $e^{-V}$ is Lebesgue integrable. Its target is the probability measure $\pi_V(dx)\propto e^{-V(x)}dx$ (the published `gibbs V`).
--
--   3. **Entropy, variance, energy.** For a measure $\mu$ on $\mathbb R^d$ and real functions $g,f$,
--   $$\mathrm{Ent}_\mu(g)=\int g\log g\,d\mu-\Big(\int g\,d\mu\Big)\log\Big(\int g\,d\mu\Big),\qquad \mathrm{Var}_\mu(f)=\int f^2\,d\mu-\Big(\int f\,d\mu\Big)^2,\qquad \mathcal E(f)=\int\|\nabla f\|^2\,d\mu,$$
--   with $0\log0:=0$.
--
--   4. **Log-Sobolev inequality (Definition 2.3).** For $\alpha>0$, $\mu$ satisfies $\mathrm{LSI}(\alpha)$ if
--   $$\mathrm{Ent}_\mu(f^2)\le\frac2\alpha\,\mathcal E(f)\qquad\text{for every test function }f\in C_c^\infty(\mathbb R^d).$$
--
--   5. **Poincaré inequality (Definition 2.4).** For $\alpha>0$, $\mu$ satisfies $\mathrm{PI}(\alpha)$ if
--   $$\mathrm{Var}_\mu(f)\le\frac1\alpha\,\mathcal E(f)\qquad\text{for every test function }f\in C_c^\infty(\mathbb R^d).$$
--
--   6. **Warm start (§2.2).** For $M\ge1$, a distribution $\nu$ is **$M$-warm** with respect to $\pi$ if $\nu\ll\pi$ and $\frac{d\nu}{d\pi}\le M$ holds $\pi$-almost everywhere.
--
--   For an $L$-smooth potential whose target satisfies $\mathrm{LSI}(\alpha)$, the ratio $\kappa=L/\alpha$ plays the role of the condition number; Theorem 9 of the source is an $\Omega(\kappa)$ query lower bound for this class.
--
--   **Formalization Note.** The source states Definitions 2.3 and 2.4 for measures on $\mathbb R^d$, closed balls, spheres and intervals; this file contains only the case of $\mathbb R^d$, where the test functions are $C_c^\infty(\mathbb R^d)$ and the energy is the Euclidean gradient energy. All integrals are Bochner integrals; for a finite measure $\mu$ and $f\in C_c^\infty$ every integrand is bounded and continuous, so no integral takes a default value. `Real.log 0 = 0` gives $0\log0=0$. The predicates take a real $\alpha$, $L$ or $M$ and are meant for $\alpha>0$, $L\ge0$, $M\ge1$; the bound $d\nu/d\pi\le M$ compares the Radon–Nikodym derivative in $[0,\infty]$ with `ENNReal.ofReal M`. The platform also has `PhiSobBayes.LogSobolev` and `ThinShellSampling.LSI`, which use other classes of test functions (positive smooth functions, and locally Lipschitz functions in $L^2$ with the local slope); they are not used here because the source's Definition 2.3 takes $C_c^\infty(\mathbb R^d)$.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 13–14 (PDF p. 16–17): Definition 2.1, Definition 2.3, Definition 2.4, and the paragraph "Warm start" of §2.2

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery

/-!
# Smoothness, log-Sobolev and Poincaré inequalities, warm starts (§2.1–§2.2)

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813 (held version dated November 3, 2026),
p. 13–14: Definition 2.1 (smoothness), Definition 2.3 (log-Sobolev inequality), Definition 2.4
(Poincaré inequality), and the paragraph "Warm start" of §2.2.

Conventions.
* Points of `ℝ^d` are `OAI.LogConcaveSampling.Point d = EuclideanSpace ℝ (Fin d)`.
* The measures here are probability measures on `ℝ^d`; the test functions are `C_c^∞(ℝ^d)` and
  the energy is the gradient energy `E(f) = ∫ ‖∇f‖² dμ` (the paper's defaults on `ℝ^d`).
* `Real.log 0 = 0`, so `g * Real.log g` carries the convention `0 log 0 = 0`.
-/

namespace SampQueryLB.LSISampling

open MeasureTheory OAI.LogConcaveSampling
open scoped ENNReal ContDiff

noncomputable section

/-- Definition 2.1: `V` is `L`-smooth, `‖∇V(x) − ∇V(y)‖ ≤ L ‖x − y‖` for all `x, y`. -/
def LSmooth {d : ℕ} (V : Point d → ℝ) (L : ℝ) : Prop :=
  ∀ x y : Point d, ‖gradient V x - gradient V y‖ ≤ L * ‖x - y‖

/-- A potential in the sense of §2.1 has `∫ e^{-V} dx < ∞`. -/
def IntegrableGibbs {d : ℕ} (V : Point d → ℝ) : Prop :=
  Integrable (fun x : Point d => Real.exp (-V x)) volume

/-- The entropy `Ent_μ(g) = ∫ g log g dμ − (∫ g dμ) log (∫ g dμ)`, with `0 log 0 = 0`. -/
def ent {d : ℕ} (μ : Measure (Point d)) (g : Point d → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

/-- The variance `Var_μ(f) = ∫ f² dμ − (∫ f dμ)²`. -/
def var {d : ℕ} (μ : Measure (Point d)) (f : Point d → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2

/-- The gradient energy `E(f) = ∫ ‖∇f‖² dμ`. -/
def energy {d : ℕ} (μ : Measure (Point d)) (f : Point d → ℝ) : ℝ :=
  ∫ x, ‖gradient f x‖ ^ 2 ∂μ

/-- Definition 2.3: `μ` satisfies `LSI(α)`, `Ent_μ(f²) ≤ (2/α) E(f)` for every test function
`f ∈ C_c^∞(ℝ^d)`. -/
def SatisfiesLSI {d : ℕ} (μ : Measure (Point d)) (α : ℝ) : Prop :=
  ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ent μ (fun x => f x ^ 2) ≤ 2 / α * energy μ f

/-- Definition 2.4: `μ` satisfies `PI(α)`, `Var_μ(f) ≤ (1/α) E(f)` for every test function
`f ∈ C_c^∞(ℝ^d)`. -/
def SatisfiesPI {d : ℕ} (μ : Measure (Point d)) (α : ℝ) : Prop :=
  ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    var μ f ≤ 1 / α * energy μ f

/-- §2.2, "Warm start": `ν` is `M`-warm with respect to `π`, that is `ν ≪ π` and `dν/dπ ≤ M`
holds `π`-almost everywhere. -/
def IsWarm {d : ℕ} (ν π : Measure (Point d)) (M : ℝ) : Prop :=
  ν ≪ π ∧ ∀ᵐ x ∂π, ν.rnDeriv π x ≤ ENNReal.ofReal M

end

end SampQueryLB.LSISampling


