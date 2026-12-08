-- Prove2me | Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
-- name    : QBehNSA_Semialgebraic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:42.232095+00:00
-- url     : https://prove2.me/theorems/9d30796c-a5cd-5796-ad9e-f1985a68816e
-- title:
--   Semialgebraic sets, semianalyticity at a point, finite semialgebraic lifts and semidefinite representations
-- statement:
--   All sets lie in a finite-dimensional real space $\mathbb R^\iota$.
--
--   1. $S$ is **semialgebraic** if there are real polynomials $f_1,\dots,f_N$ (arbitrary real coefficients) and a set $\Sigma$ of sign vectors with $S=\{x:(\operatorname{sign}f_1(x),\dots,\operatorname{sign}f_N(x))\in\Sigma\}$; equivalently, $S$ is a finite Boolean combination of polynomial equations and inequalities.
--   2. $S$ is **semianalytic at $p$** if there are an open $U\ni p$, functions $f_1,\dots,f_N$ real analytic on $U$ and a finite Boolean formula on their signs (a set of sign vectors) describing $S\cap U$.
--   3. $C$ has a **finite semialgebraic lift** if $C=\{p:\exists z\in\mathbb R^r,\ (p,z)\in Z\}$ for some $r$ and a semialgebraic $Z\subseteq\mathbb R^\iota\times\mathbb R^r$ (Eq. (16)).
--   4. $C$ has an **exact finite semidefinite representation** if there are finitely many affine linear matrix inequalities $M_0^l+\sum_c p_cM_c^l+\sum_s z_sN_s^l\succeq0$ with complex Hermitian coefficient matrices (real symmetric ones included) and finitely many real affine equalities in $(p,z)$, $z\in\mathbb R^r$, such that $C$ is the set of $p$ for which some $z$ satisfies all of them.
--
--   **Formalization Note** A Boolean formula on finitely many polynomial sign conditions is the same thing as a set of sign vectors. All matrix inequalities share one size $k$; smaller blocks are padded with zero rows and columns, which preserves positive semidefiniteness.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, p. 1; Sec. S1, p. 6; Proposition S9, p. 10; Eq. (16), p. 4; Corollary S11, p. 11

import Mathlib

open scoped ComplexOrder

namespace QBehNSA

/-!
# Semialgebraic sets, semianalyticity at a point, finite lifts and semidefinite representations

Gao, Ji, Liu, *Quantum Behaviors Are Not Semialgebraic*, arXiv:2609.18865v1: p. 1 and Sec. S1
(p. 6) for semialgebraicity ("finite Boolean combinations of polynomial equations and
inequalities", "arbitrary real coefficients"); Proposition S9 (p. 10) for semianalyticity at a
point; Eq. (16) (p. 4) and Corollary S11 (p. 11) for finite lifts and semidefinite representations.

All sets live in a finite-dimensional real space `ι → ℝ` (`ι` a finite type of coordinates).

* `IsSemialgebraic S`: there are finitely many real polynomials `f₁, …, f_N` (arbitrary real
  coefficients) and a set `Σ` of sign vectors with `S = {x | (sign f₁(x), …, sign f_N(x)) ∈ Σ}`.
  A finite Boolean combination of polynomial equations and inequalities is decided by the signs of
  the polynomials that occur in it, so it is such a set; conversely `Σ` is finite and each sign
  vector is a conjunction of sign conditions, so every such set is a finite Boolean combination.
* `IsSemianalyticAt S p`: there are an open `U ∋ p`, finitely many functions `f₁, …, f_N` real
  analytic on `U` and a set of sign vectors (a finite Boolean formula on their signs) describing
  `S ∩ U`. Values of `f_r` outside `U` play no role.
* `IsSemialgebraicProjection C`: `C = {p | ∃ z ∈ ℝ^r, (p, z) ∈ Z}` for some `r` and a semialgebraic
  `Z ⊆ ℝ^(ι ⊕ Fin r)` (Eq. (16)).
* `HasSDPRepresentation C`: finitely many affine linear matrix inequalities
  `M₀ˡ + Σ_c p_c M_cˡ + Σ_s z_s N_sˡ ⪰ 0` with complex Hermitian `k × k` coefficient matrices (real
  symmetric matrices are a special case) and finitely many real affine equalities in `(p, z)`,
  with `C = {p | ∃ z ∈ ℝ^r, all hold}`: arbitrary real (complex) coefficients and finitely many
  auxiliary variables.
-/

/-- **Semialgebraic set** (arXiv:2609.18865v1, p. 1 and Sec. S1, p. 6): `S ⊆ ℝ^ι` is the set of
points whose sign vector under finitely many real polynomials lies in a prescribed set `sv` of
sign vectors (a finite Boolean combination of polynomial conditions, arbitrary real
coefficients). -/
def IsSemialgebraic {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) : Prop :=
  ∃ (N : ℕ) (f : Fin N → MvPolynomial ι ℝ) (sv : Set (Fin N → SignType)),
    S = {x | (fun r => SignType.sign (MvPolynomial.eval x (f r))) ∈ sv}

/-- **Semianalytic at a point** (arXiv:2609.18865v1, Proposition S9, p. 10): there are an open
neighbourhood `U` of `p`, finitely many functions real analytic on `U`, and a finite Boolean
formula on their signs (a set `sv` of sign vectors) that describes `S ∩ U`. -/
def IsSemianalyticAt {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (p : ι → ℝ) : Prop :=
  ∃ U : Set (ι → ℝ), IsOpen U ∧ p ∈ U ∧
    ∃ (N : ℕ) (f : Fin N → (ι → ℝ) → ℝ) (sv : Set (Fin N → SignType)),
      (∀ r, AnalyticOnNhd ℝ (f r) U) ∧
      S ∩ U = {x | x ∈ U ∧ (fun r => SignType.sign (f r x)) ∈ sv}

/-- **Finite semialgebraic lift** (arXiv:2609.18865v1, Eq. (16), p. 4; Corollary S11, p. 11):
`C` is the coordinate projection of a semialgebraic set `Z ⊆ ℝ^ι × ℝ^r` for some finite `r`. -/
def IsSemialgebraicProjection {ι : Type} [Fintype ι] (C : Set (ι → ℝ)) : Prop :=
  ∃ (r : ℕ) (Z : Set (ι ⊕ Fin r → ℝ)), IsSemialgebraic Z ∧
    C = {p | ∃ z : Fin r → ℝ, Sum.elim p z ∈ Z}

/-- **Exact finite semidefinite representation** (arXiv:2609.18865v1, Corollary S11, p. 11, and
p. 4): finitely many (`nL`) affine linear matrix inequalities of size `k` with complex Hermitian
coefficient matrices and finitely many (`nE`) real affine equalities in `(p, z)`, `z ∈ ℝ^r`
auxiliary, such that `C = {p | ∃ z, every LMI and every equality holds}`. -/
def HasSDPRepresentation {ι : Type} [Fintype ι] (C : Set (ι → ℝ)) : Prop :=
  ∃ (r k nL nE : ℕ) (M₀ : Fin nL → Matrix (Fin k) (Fin k) ℂ)
    (Mp : Fin nL → ι → Matrix (Fin k) (Fin k) ℂ) (Mz : Fin nL → Fin r → Matrix (Fin k) (Fin k) ℂ)
    (e₀ : Fin nE → ℝ) (ep : Fin nE → ι → ℝ) (ez : Fin nE → Fin r → ℝ),
    (∀ l, (M₀ l).IsHermitian ∧ (∀ c, (Mp l c).IsHermitian) ∧ ∀ s, (Mz l s).IsHermitian) ∧
    C = {p | ∃ z : Fin r → ℝ,
      (∀ l, (M₀ l + ∑ c, (p c : ℂ) • Mp l c + ∑ s, (z s : ℂ) • Mz l s).PosSemidef) ∧
      ∀ e, e₀ e + ∑ c, ep e c * p c + ∑ s, ez e s * z s = 0}

end QBehNSA


