-- Prove2me | Definitions.hex_fd.hex_4c.Def_ApproxQCA1D_ApproxAlg
-- name    : ApproxQCA1D_ApproxAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:31.147082+00:00
-- url     : https://prove2.me/theorems/fd4cac90-a907-51ca-9012-bfdeeeada022
-- title:
--   $\varepsilon$-C*-algebras, $\varepsilon$-subalgebras and submultiplicative norms
-- statement:
--   An **$\varepsilon$-C\*-algebra** (Definition 6.1, after Kitaev), $0\le\varepsilon<1$, is a Banach space $A$ with a bilinear multiplication $x,y\mapsto xy$, a conjugate-linear involution $x\mapsto x^*$ and an approximate unit $e$ such that for all $x,y,z\in A$
--   $$\|xy\|\le(1+\varepsilon)\|x\|\|y\|,\qquad \|(xy)z-x(yz)\|\le\varepsilon\|x\|\|y\|\|z\|,$$
--   $$\|x^*\|=\|x\|,\qquad \|x^*x\|\ge(1-\varepsilon)\|x\|^2,\qquad (xy)^*=y^*x^*,$$
--   $$\|xe-x\|\le\varepsilon\|x\|,\qquad \|ex-x\|\le\varepsilon\|x\|,\qquad |\|e\|-1|\le\varepsilon,\qquad e^*=e.$$
--
--   A pair $(S,Q)$ with $Q:B(H)\to B(H)$ linear and $S=\operatorname{image}(Q)$ is an **$\varepsilon$-subalgebra** (Definition 6.6) if $Q^2=Q$, $Q(x^*)=Q(x)^*$ for all $x$, $\|Q\|\le1+\varepsilon$, and $S$ is $\varepsilon$-closed under multiplication: for $x,y\in S$ there is $z\in S$ with $\|xy-z\|\le\varepsilon\|x\|\|y\|$. Here $H=\mathbb C^\iota$ is finite-dimensional, as are all algebras of the paper.
--
--   A **submultiplicative norm** on the algebra of linear maps $L(H)\to L(H)$ (Lemma 6.8) is a norm $N$ with $N(ST)\le N(S)N(T)$ for the composition; no normalisation of $N(\mathrm{id})$ is assumed.
--
--   These notions carry the robust-intersection argument of Section 6.
--
--   **Formalization Note** The involution of an $\varepsilon$-C\*-algebra is a conjugate-linear map (`A →ₗ⋆[ℂ] A`) with $(x^*)^*=x$; $0\le\varepsilon<1$ is part of the structure. Definition 6.2 ($\delta$-homomorphisms) is not needed by any statement of this mission and is not formalized.
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, pp. 12–13 (Definition 6.1), p. 14 (Definition 6.6, Lemma 6.8)

import Mathlib

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ApproxQCA1D

/-! # Approximate C*-algebras, ε-subalgebras and submultiplicative norms
(arXiv:2603.08702v1, Section 6, pp. 12–14) -/

/-- Definition 6.1 (pp. 12–13, after Kitaev): an `ε`-C*-algebra, `0 ≤ ε < 1`, on a Banach space
`A`: a bilinear multiplication `x, y ↦ x y`, a conjugate-linear involution `x ↦ x*` and an
approximate unit `e` with
`‖xy‖ ≤ (1+ε)‖x‖‖y‖`, `‖(xy)z - x(yz)‖ ≤ ε‖x‖‖y‖‖z‖`, `‖x*‖ = ‖x‖`, `‖x*x‖ ≥ (1-ε)‖x‖²`,
`(xy)* = y*x*`, `‖xe - x‖ ≤ ε‖x‖`, `‖ex - x‖ ≤ ε‖x‖`, `|‖e‖ - 1| ≤ ε` and `e* = e`. -/
structure EpsCStarAlg (ε : ℝ) (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] where
  /-- the bilinear multiplication `x, y ↦ x y` -/
  mul : A →ₗ[ℂ] A →ₗ[ℂ] A
  /-- the conjugate-linear involution `x ↦ x*` -/
  inv : A →ₗ⋆[ℂ] A
  /-- the approximate unit -/
  e : A
  eps_nonneg : 0 ≤ ε
  eps_lt_one : ε < 1
  inv_inv : ∀ x, inv (inv x) = x
  norm_mul_le : ∀ x y, ‖mul x y‖ ≤ (1 + ε) * ‖x‖ * ‖y‖
  assoc_le : ∀ x y z, ‖mul (mul x y) z - mul x (mul y z)‖ ≤ ε * ‖x‖ * ‖y‖ * ‖z‖
  norm_inv : ∀ x, ‖inv x‖ = ‖x‖
  cstar_ge : ∀ x, (1 - ε) * ‖x‖ ^ 2 ≤ ‖mul (inv x) x‖
  inv_mul : ∀ x y, inv (mul x y) = mul (inv y) (inv x)
  unit_right : ∀ x, ‖mul x e - x‖ ≤ ε * ‖x‖
  unit_left : ∀ x, ‖mul e x - x‖ ≤ ε * ‖x‖
  norm_unit : |‖e‖ - 1| ≤ ε
  inv_unit : inv e = e

/-- Definition 6.6 (p. 14), with `B(H) = Matrix ι ι ℂ` (`H = ℂ^ι` finite-dimensional, as all
algebras in the paper are): `(S, Q)` with `S = image(Q)` is an `ε`-subalgebra if `Q` is a linear
idempotent, `Q(x*) = Q(x)*`, `‖Q‖ ≤ 1 + ε` (operator norm of `Q` for the operator norm on
`B(H)`), and `S` is `ε`-closed under multiplication: for `x, y ∈ S` there is `z ∈ S` with
`‖xy - z‖ ≤ ε‖x‖‖y‖`. -/
structure IsEpsSubalgebra {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (Q : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop where
  closed : ∀ x ∈ LinearMap.range Q, ∀ y ∈ LinearMap.range Q,
    ∃ z ∈ LinearMap.range Q, ‖x * y - z‖ ≤ ε * ‖x‖ * ‖y‖
  idem : Q ∘ₗ Q = Q
  map_star : ∀ x, Q (star x) = star (Q x)
  norm_le : ∀ x, ‖Q x‖ ≤ (1 + ε) * ‖x‖

/-- A submultiplicative norm on the algebra of linear maps `L(H) → L(H)` (Lemma 6.8, p. 14):
`N(S + T) ≤ N(S) + N(T)`, `N(c T) = |c| N(T)`, `N(T) = 0 ⇒ T = 0` and `N(S T) ≤ N(S) N(T)`
(composition). No normalisation of `N(id)` is assumed. -/
structure IsSubmultNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Module.End ℂ (Matrix ι ι ℂ) → ℝ) : Prop where
  add_le : ∀ S T, N (S + T) ≤ N S + N T
  smul : ∀ (c : ℂ) T, N (c • T) = ‖c‖ * N T
  eq_zero : ∀ T, N T = 0 → T = 0
  mul_le : ∀ S T, N (S * T) ≤ N S * N T

end ApproxQCA1D


