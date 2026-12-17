-- Prove2me | Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
-- name    : CarbonPricingTraffic_Potentials
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:09.156518+00:00
-- url     : https://prove2.me/theorems/36c6922a-82b2-55b7-a79c-64f96e75cd81
-- title:
--   Potentials, positive homogeneity, program (P), KKT multipliers and LP (7)
-- statement:
--   1. **Potential** (Definition 4.1, p. 19): $\Phi:\mathbb R^P_{\ge0}\to\mathbb R$ differentiable with $\nabla\Phi(x)=\tau(x)$ for every $x\in F$ (for Proposition 4.2: for every $x\ge0$); a **convex potential** is also convex on $\mathbb R^P_{\ge0}$.
--   2. **Positive homogeneity of degree $\kappa\ge0$** (p. 21): $h(ax)=a^\kappa h(x)$ for all $a>0$, $x\ge0$.
--   3. **Program (P)** (Theorem 4.1): $\min_{x\in F}\Phi(x)$ s.t. $h_j(x)\le B_j$ for all $j$ (Theorem 4.1 takes $h_j=\alpha_j\Psi_j+\beta_j$); its optimal solutions and optimal value.
--   4. **KKT multiplier vector**: $\lambda\in\mathbb R^J_{\ge0}$ with $\inf_{x\in F}\big(\Phi(x)+\sum_j\lambda_j(h_j(x)-B_j)\big)$ equal to the optimal value of (P).
--   5. **LP (7)** for $x^*$: $x^*$ minimizes $\langle\tau(x^*),x\rangle$ over $x\in F$ with $\langle g_j(x^*),x-x^*\rangle\le0$ for every $j$ with $h_j(x^*)=B_j$.
--   6. $\Psi$ is **affine on $\mathbb R^P_{\ge0}$** if $\Psi(x)=\langle a,x\rangle+b$ there.
--   7. $\beta(0)=0$, $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$ (Corollary 4.3; exponent corrected from the printed $d+1/d$).
--
--   **Formalization Note** Derivatives on the closed orthant are within-derivatives (`fderivWithin` on `Set.Ici 0`), unique there. The two values in the KKT definition are real `sInf`s of images; under the theorems' hypotheses (feasible (P), potentials continuous on the compact $F$) they are attained minima.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Definition 4.1, Theorem 4.1, pp. 18–23

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-!
# Potentials, positive homogeneity, the convex program (P), KKT multipliers and LP (7)

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2: Definition 4.1 (p. 18), externality potentials (p. 19), Theorem 4.1's
program (P), KKT multiplier vectors and LP (7) (p. 19), positive homogeneity (p. 21) and the
constant `β(d)` of Corollary 4.3 (p. 23).

**Formalization Note.**
* Potentials are functions `Φ : ℝ^P → ℝ` of which only the values on the closed orthant
  `ℝ^P_{≥0} = Set.Ici 0` matter. "Differentiable on `ℝ^P_{≥0}`" is `DifferentiableOn ℝ Φ (Set.Ici 0)`
  (derivatives within the orthant, which are unique there: the orthant is convex with nonempty
  interior); the gradient is read off `fderivWithin ℝ Φ (Set.Ici 0) x` on the unit vectors.
* `HasPotentialOn S Φ c`: `Φ` is differentiable on `ℝ^P_{≥0}` and `∇Φ(x) = c(x)` for every
  `x ∈ S`. Definition 4.1 and the externality potentials use `S = F`; Proposition 4.2 uses
  `S = ℝ^P_{≥0}` (the domain of its `g`). `IsConvexPotential` adds convexity on `ℝ^P_{≥0}`.
* `PosHomogeneous h κ` (p. 21): `h(a x) = a^κ h(x)` for all real `a > 0` and `x ≥ 0` (`a^κ` the
  real power).
* Program (P) is written with constraint functions `h j`; Theorem 4.1 uses
  `h j x = α_j Ψ_j(x) + β_j`, Corollary 4.1 uses `h j = G_j`. `IsOptimalP` is "x is an optimal
  solution of (P)".
* The optimal value of (P) and the infimum of the Lagrangian over `F` are real `sInf`s of images.
  Under the hypotheses of every theorem using them ((P) feasible; `Φ, Ψ_j` differentiable, hence
  continuous, on `ℝ^P_{≥0} ⊇ F`; `F` compact and nonempty) both sets are nonempty and compact, so
  these are the minimum values.
* `IsKKTMultiplier` is the paper's definition (equality of these two values), with `λ ∈ ℝ^J_{≥0}`.
* `betaFn d` is `β(0) = 0`, `β(d) = d/(d+1)^{(d+1)/d}` (`d > 0`); the exponent `(d+1)/d` repairs the
  printed `d+1/d` (Corollary 4.3), see the correction recorded on that item.
-/

open scoped BigOperators

section Orthant

variable {ι : Type} [Fintype ι]

/-- `Φ` is a potential of `c` on `S`: differentiable on `ℝ^ι_{≥0}` (within the orthant) with
gradient `c(x)` at every `x ∈ S`. -/
def HasPotentialOn (S : Set (ι → ℝ)) (Φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → ι → ℝ) : Prop :=
  open Classical in
  DifferentiableOn ℝ Φ (Set.Ici 0) ∧
    ∀ x ∈ S, ∀ a : ι, fderivWithin ℝ Φ (Set.Ici 0) x (Pi.single a 1) = c x a

/-- A convex potential on `S`: a potential on `S` that is convex on `ℝ^ι_{≥0}`. -/
def IsConvexPotential (S : Set (ι → ℝ)) (Φ : (ι → ℝ) → ℝ) (c : (ι → ℝ) → ι → ℝ) : Prop :=
  HasPotentialOn S Φ c ∧ ConvexOn ℝ (Set.Ici 0) Φ

/-- Positive homogeneity of degree `κ` on `ℝ^ι_{≥0}` (p. 21): `h(a x) = a^κ h(x)` for `a > 0`, `x ≥ 0`. -/
def PosHomogeneous {E : Type} [AddCommGroup E] [Module ℝ E] (h : (ι → ℝ) → E) (κ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ x ∈ Set.Ici (0 : ι → ℝ), h (a • x) = (a ^ κ) • h x

/-- `Ψ` is affine on `ℝ^ι_{≥0}`: `Ψ(x) = ⟨a, x⟩ + b` there. -/
def IsAffineOnOrthant (Ψ : (ι → ℝ) → ℝ) : Prop :=
  ∃ (a : ι → ℝ) (b : ℝ), ∀ x ∈ Set.Ici (0 : ι → ℝ), Ψ x = ∑ k, a k * x k + b

end Orthant

namespace Inst

variable (N : Inst) {J : Type} [Fintype J]

/-- The feasible set of program (P): `x ∈ F` with `h_j(x) ≤ B_j` for all `j`. -/
def feasibleP (h : J → N.Flow → ℝ) (B : J → ℝ) : Set N.Flow :=
  {x | x ∈ N.feasible ∧ ∀ j, h j x ≤ B j}

/-- `x` is an optimal solution of (P): `min_{x ∈ F} Φ(x)` s.t. `h_j(x) ≤ B_j` (p. 19). -/
def IsOptimalP (Φ : N.Flow → ℝ) (h : J → N.Flow → ℝ) (B : J → ℝ) (x : N.Flow) : Prop :=
  x ∈ N.feasibleP h B ∧ ∀ y ∈ N.feasibleP h B, Φ x ≤ Φ y

/-- The optimal value of (P). -/
noncomputable def valueP (Φ : N.Flow → ℝ) (h : J → N.Flow → ℝ) (B : J → ℝ) : ℝ :=
  sInf (Φ '' N.feasibleP h B)

/-- The Lagrangian `L(λ, x) = Φ(x) + ∑_j λ_j (h_j(x) − B_j)` of (P). -/
def lagrangian (Φ : N.Flow → ℝ) (h : J → N.Flow → ℝ) (B : J → ℝ) (price : J → ℝ)
    (x : N.Flow) : ℝ :=
  Φ x + ∑ j, price j * (h j x - B j)

/-- Theorem 4.1 (p. 19): `λ ∈ ℝ^J_{≥0}` is a KKT multiplier vector of (P) if
`inf_{x ∈ F} L(λ, x)` equals the optimal value of (P). -/
def IsKKTMultiplier (Φ : N.Flow → ℝ) (h : J → N.Flow → ℝ) (B : J → ℝ) (price : J → ℝ) : Prop :=
  (∀ j, 0 ≤ price j) ∧ sInf (N.lagrangian Φ h B price '' N.feasible) = N.valueP Φ h B

/-- `x*` minimizes LP (7) (p. 19): `min_{x ∈ F} ⟨τ(x*), x⟩` s.t. `⟨g_j(x*), x − x*⟩ ≤ 0` for the
`j` active at `x*` (`h_j(x*) = B_j`); `x*` itself is feasible for (7). -/
def SolvesLP7 (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (h : J → N.Flow → ℝ)
    (B : J → ℝ) (xs : N.Flow) : Prop :=
  xs ∈ N.feasible ∧ ∀ x ∈ N.feasible,
    (∀ j, h j xs = B j → ∑ ip, g j xs ip * (x ip - xs ip) ≤ 0) →
      ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ xs ip * x ip

end Inst

/-- `β(0) = 0` and `β(d) = d / (d+1)^{(d+1)/d}` for `d > 0` (Corollary 4.3, p. 23, exponent
corrected from the printed `d+1/d`). -/
noncomputable def betaFn (d : ℝ) : ℝ :=
  if d = 0 then 0 else d / (d + 1) ^ ((d + 1) / d)

end CarbonPricingTraffic


