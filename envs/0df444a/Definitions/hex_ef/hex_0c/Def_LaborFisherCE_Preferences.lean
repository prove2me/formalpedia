-- Prove2me | Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences
-- name    : LaborFisherCE_Preferences
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:16.803182+00:00
-- url     : https://prove2.me/theorems/ef0c5359-41b6-5aa3-9f69-88acc5847308
-- title:
--   Strongly increasing, locally non-satiated, (strictly) quasiconcave/quasiconvex functions; Assumptions 2–3; Pareto optimality (Definitions 3–6)
-- statement:
--   All notions are on bundles in $\mathbb R^k_+$.
--   * **Definition 3.** $f$ is *strongly increasing* if $f(z')>f(z)$ whenever $z'\ge z$ and $z'_\ell>z_\ell$ for some $\ell$.
--   * **Definition 4.** $f$ is *locally non-satiated* if for every $z$ there is a coordinate $\ell$ with $f(z')>f(z)$ whenever $z'\ge z$ and $z'_\ell>z_\ell$.
--   * **Definition 5.** $f$ is *quasiconcave* on $S$ if $f(\lambda x+(1-\lambda)y)\ge\min\{f(x),f(y)\}$ for $x,y\in S$, $\lambda\in[0,1]$; *strictly quasiconcave* if $f(\lambda x+(1-\lambda)y)>\min\{f(x),f(y)\}$ for $x\ne y$ in $S$, $\lambda\in(0,1)$; *quasiconvex* if $f(\lambda x+(1-\lambda)y)\le\max\{f(x),f(y)\}$.
--   * **Assumption 2.** Every utility is continuous, locally non-satiated and strictly quasiconcave; every disutility is continuous, strongly increasing and quasiconvex.
--   * **Assumption 3.** For every task $\ell$ some user $i$ has $u_i(x'_i)>u_i(x_i)$ whenever $x'_i\ge x_i$ and $x'_{i\ell}>x_{i\ell}$.
--   * A **feasible allocation** is $(x,y)\ge0$ with $\sum_ix_{i\ell}\le\sum_jy_{j\ell}$ for every task. **Definition 6.** It is *Pareto optimal* if no feasible $(x',y')$ has $u_i(x'_i)\ge u_i(x_i)$ for all $i$, $d_j(y'_j)\le d_j(y_j)$ for all $j$, with one inequality strict.
--
--   **Formalization Note** The paper writes Definitions 3–4 for $f:\mathbb R^k\to\mathbb R$; they are required here on $\mathbb R^k_+$, where agents consume (the printed property on $\mathbb R^k$ implies this one), and continuity is `ContinuousOn` the orthant. Strict quasiconcavity is required for $x\ne y$: as printed ("for any $x,y\in S$"), $x=y$ would demand $f(x)>f(x)$ and no function would qualify. The paper's remarks that concave functions are strictly quasiconcave (p. 21) and that linear markets satisfy Assumption 2 (pp. 20, 23) are false (a linear function is not strictly quasiconcave) and are not used.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, p. 21, Definitions 3–6, Assumption 2, feasible allocations; p. 23, Assumption 3

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# Preference classes, Assumptions 2–3, feasible and Pareto optimal allocations

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Appendix A.1 (p. 21:
Definitions 3–6, Assumption 2, feasible allocations) and A.2 (p. 23: Assumption 3).

Domain. The paper writes Definitions 3–4 for `f : ℝ^k → ℝ`, but agents only ever evaluate
bundles in `ℝ^k_+`; every notion here is required on `ℝ^k_+` only. A function satisfying the
printed property on `ℝ^k` satisfies this one.

Strict quasiconcavity (Definition 5) is required for `x ≠ y`: as printed ("for any `x, y ∈ S`")
the choice `x = y` would demand `f(x) > f(x)`, so no function would qualify; `x ≠ y` is the
standard reading.
-/

namespace LaborFisherCE

open Finset

/-- **Definition 3** on `ℝ^k_+`: `f` is strongly increasing if `f(z') > f(z)` whenever
`z' ≥ z` and `z'_ℓ > z_ℓ` for some `ℓ`. -/
def StronglyIncreasing {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ z ∈ orthant k, ∀ z' : Fin k → ℝ, z ≤ z' → (∃ ℓ, z ℓ < z' ℓ) → f z < f z'

/-- **Definition 4** on `ℝ^k_+`: `f` is locally non-satiated if for every `z` there is a
coordinate `ℓ` with `f(z') > f(z)` whenever `z' ≥ z` and `z'_ℓ > z_ℓ`. -/
def LocallyNonSatiated {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ z ∈ orthant k, ∃ ℓ, ∀ z' : Fin k → ℝ, z ≤ z' → z ℓ < z' ℓ → f z < f z'

/-- **Definition 5** (quasiconcave): `f(λx + (1−λ)y) ≥ min{f(x), f(y)}` for `x, y ∈ S`,
`λ ∈ [0, 1]`. -/
def IsQuasiconcaveOn {k : ℕ} (S : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → min (f x) (f y) ≤ f (t • x + (1 - t) • y)

/-- **Definition 5** (strictly quasiconcave): `f(λx + (1−λ)y) > min{f(x), f(y)}` for
`x ≠ y` in `S` and `λ ∈ (0, 1)`. -/
def IsStrictlyQuasiconcaveOn {k : ℕ} (S : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ t : ℝ, 0 < t → t < 1 → min (f x) (f y) < f (t • x + (1 - t) • y)

/-- **Definition 5** (quasiconvex): `f(λx + (1−λ)y) ≤ max{f(x), f(y)}` for `x, y ∈ S`,
`λ ∈ [0, 1]`. -/
def IsQuasiconvexOn {k : ℕ} (S : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f (t • x + (1 - t) • y) ≤ max (f x) (f y)

/-- **Assumption 2**, p. 21: every utility is continuous, locally non-satiated and strictly
quasiconcave; every disutility is continuous, strongly increasing and quasiconvex
(on `ℝ^k_+`). -/
def Market.Assumption2 {n m k : ℕ} (M : Market n m k) : Prop :=
  (∀ i, ContinuousOn (M.u i) (orthant k) ∧ LocallyNonSatiated (M.u i) ∧
      IsStrictlyQuasiconcaveOn (orthant k) (M.u i)) ∧
    ∀ j, ContinuousOn (M.d j) (orthant k) ∧ StronglyIncreasing (M.d j) ∧
      IsQuasiconvexOn (orthant k) (M.d j)

/-- **Assumption 3**, p. 23: for every task `ℓ` some user `i` has `u_i(x'_i) > u_i(x_i)`
whenever `x'_i ≥ x_i ≥ 0` and `x'_iℓ > x_iℓ`. -/
def Market.Assumption3 {n m k : ℕ} (M : Market n m k) : Prop :=
  ∀ ℓ, ∃ i, ∀ z ∈ orthant k, ∀ z' : Fin k → ℝ, z ≤ z' → z ℓ < z' ℓ → M.u i z < M.u i z'

/-- A feasible allocation (p. 21): nonnegative bundles with `Σ_i x_iℓ ≤ Σ_j y_jℓ` for every
task (excess labor supply allowed). -/
def FeasibleAlloc {n m k : ℕ} (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ) : Prop :=
  (∀ i, x i ∈ orthant k) ∧ (∀ j, y j ∈ orthant k) ∧ ∀ ℓ, ∑ i, x i ℓ ≤ ∑ j, y j ℓ

/-- **Definition 6**, p. 21: a feasible allocation `(x, y)` is Pareto optimal if no feasible
`(x', y')` has `u_i(x'_i) ≥ u_i(x_i)` for all `i`, `d_j(y'_j) ≤ d_j(y_j)` for all `j`, and one of
these inequalities strict. -/
def Market.IsParetoOptimal {n m k : ℕ} (M : Market n m k) (x : Fin n → Fin k → ℝ)
    (y : Fin m → Fin k → ℝ) : Prop :=
  FeasibleAlloc x y ∧
    ¬ ∃ x' y', FeasibleAlloc x' y' ∧ (∀ i, M.u i (x i) ≤ M.u i (x' i)) ∧
      (∀ j, M.d j (y' j) ≤ M.d j (y j)) ∧
      ((∃ i, M.u i (x i) < M.u i (x' i)) ∨ ∃ j, M.d j (y' j) < M.d j (y j))

end LaborFisherCE


