-- Prove2me | Definitions.hex_b4.hex_8c.Def_FrictionAuction_Lyapunov
-- name    : FrictionAuction_Lyapunov
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:39.704961+00:00
-- url     : https://prove2.me/theorems/b48c75e0-abd1-5429-a638-e307fc3414d9
-- title:
--   Subdifferentials, Problem 6.2, the scaled Lyapunov function and scaled polyhedral L♮-convexity
-- statement:
--   1. For $L:\mathbb R^M\to\mathbb R$: $\partial L(p)=\{g:L(p')\ge L(p)+\langle g,p'-p\rangle\ \forall p'\}$; $L$ is **polyhedral convex** if it is a maximum of finitely many affine functions; $L'(p;v)=\lim_{\varepsilon\to+0}(L(p+\varepsilon v)-L(p))/\varepsilon$.
--   2. **Problem 6.2** (for $\bar p$ the minimum equilibrium price): $L$ polyhedral convex, $L\ge0$ on $\mathbb R^M_+$, $d(p)\in\mathbb R^M_{++}$, and for every $p\in\mathbb R^M_+$, $p\le\bar p$: (i) $\partial L(p)=d_p^{-1}\circ(s-\operatorname{conv}\sum_iD_i(p))$ and (ii) $0\in\partial L(p)\iff L'(p;d_p\circ\chi_X)\ge0$ for all $X\subseteq M$.
--   3. The **scaled Lyapunov function** (17): $\tilde L(p)=\sum_i\max_{x\in[0,s]_{\mathbb Z}}\big(v_i(x)/\alpha_i-\sum_j\beta_jp_jx_j\big)+\sum_j\beta_jp_js_j$.
--   4. **Definition 6.7**: $g:\mathbb R^M_+\to\mathbb R\cup\{+\infty\}$ with nonempty domain and polyhedral epigraph is scaled polyhedral L$^\natural$-convex with respect to $\tau\in\mathbb R^M_{++}$ if $g(p)+g(p')\ge g((p-\lambda\tau)\vee p')+g(p\wedge(p'+\lambda\tau))$ for $p,p'\in\operatorname{dom}g$, $\lambda\ge0$.
--
--   **Formalization Note** (16) equates a convex set with $d_p^{-1}\circ(s-\sum_iD_i(p))$, a finite set; it is read with the convex hull of the Minkowski sum, as the proof of Theorem 6.4 computes it (p. 24). $L$ is a function on $\mathbb R^M$ and $\partial L$ is taken in $\mathbb R^M$, as for the formula (17): restricted to $\mathbb R^M_+$ the subdifferential would gain the normal cone of $\mathbb R^M_+$ at prices with $p_j=0$.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Problem 6.2 (pp. 22–23), eq. (17) (p. 23), Definition 6.7 (p. 24)

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-!
# Potential functions: subdifferentials, Problem 6.2, the scaled Lyapunov function and scaled
polyhedral L♮-convexity

Oki and Sato, arXiv:2604.10563v3: Problem 6.2 (pp. 22–23), the scaled Lyapunov function (17)
(p. 23) and Definition 6.7 (p. 24).

**Formalization Note.**
* A function `L` of Problem 6.2 is a real function on `ℝ^M` that is polyhedral convex (a maximum
  of finitely many affine functions, at least one) and nonnegative on `ℝ^M_+`; its subdifferential
  `∂L(p) = {g : L(p') ≥ L(p) + ⟨g, p' − p⟩ ∀ p' ∈ ℝ^M}` is taken in `ℝ^M`. (Restricting `L` to
  `ℝ^M_+` would add the normal cone of `ℝ^M_+` to `∂L(p)` at prices with `p_j = 0`, and (16) would
  then fail at `p = 0` for the scaled Lyapunov function; the proof of Theorem 6.4 computes the
  subdifferential of the formula (17), which is defined on all of `ℝ^M`.)
* The right-hand side of (16), `d_p^{-1} ∘ (s − ∑_i D_i(p))`, is read with the convex hull of the
  Minkowski sum `∑_i D_i(p)` (a finite set of integer vectors), as the proof of Theorem 6.4 does
  (`∂Ṽ_i(p) = conv{−x ∘ β : x ∈ D_i(p)} = −β ∘ D_i(p)`, p. 24): a subdifferential is convex.
* `dirDeriv L p v = lim_{ε→+0} (L(p + εv) − L(p))/ε` (`limUnder` along `𝓝[>] 0`); for a
  polyhedral convex `L` this one-sided limit exists.
* A direction map `d : ℝ^M_+ → ℝ^M_{++}` is a map `(M → ℝ) → (M → ℝ)` with positive values on
  `ℝ^M_+`.
* `scaledLyapunov mk α β` is `L̃(p) = ∑_i max_{x ∈ [0,s]_ℤ} (v_i(x)/α_i − ∑_j β_j p_j x_j) +
  ∑_j β_j p_j s_j` (17), for every `p ∈ ℝ^M`.
* Definition 6.7: `g : ℝ^M_+ → ℝ ∪ {+∞}` is `(M → ℝ) → WithTop ℝ`, of which only the values on
  `ℝ^M_+` matter; `dom g ≠ ∅` (within `ℝ^M_+`), the epigraph `{(p, K) : p ∈ ℝ^M_+, g(p) ≤ K}` is the
  solution set of finitely many linear inequalities in `(p, K)`, and translation-submodularity with
  respect to `τ ∈ ℝ^M_{++}` holds for `p, p' ∈ dom g` and `λ ≥ 0`.
-/

open Finset

variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq M]

/-- The subdifferential `∂L(p)` of `L : ℝ^M → ℝ` at `p`. -/
def subdiff (L : (M → ℝ) → ℝ) (p : M → ℝ) : Set (M → ℝ) :=
  {g | ∀ p' : M → ℝ, L p + ∑ j, g j * (p' j - p j) ≤ L p'}

/-- `L` is polyhedral convex: a maximum of finitely many (at least one) affine functions. -/
def IsPolyhedralConvex (L : (M → ℝ) → ℝ) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → M → ℝ) (b : Fin (k + 1) → ℝ),
    ∀ p, L p = Finset.univ.sup' Finset.univ_nonempty (fun r => ∑ j, a r j * p j + b r)

/-- One-sided directional derivative `lim_{ε → +0} (L(p + εv) − L(p))/ε` (p. 23). -/
noncomputable def dirDeriv (L : (M → ℝ) → ℝ) (p v : M → ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun ε => (L (p + ε • v) - L p) / ε)

/-- The real characteristic vector `χ_X ∈ {0, 1}^M` (p. 4). -/
def chiR (X : Finset M) : M → ℝ := fun j => if j ∈ X then 1 else 0

/-- The convex hull of the Minkowski sum `∑_i D_i(p)` (as real vectors). -/
def demandSumHull (mk : Market N M) (p : M → ℝ) : Set (M → ℝ) :=
  convexHull ℝ {y | ∃ x : N → M → ℤ, (∀ i, x i ∈ demand mk i p) ∧
    y = fun j => ∑ i, (x i j : ℝ)}

/-- The requirements of Problem 6.2 (pp. 22–23) for a potential `L` and a direction map `d`, with
`pbar` the minimum equilibrium price: `L` polyhedral convex and nonnegative on `ℝ^M_+`,
`d(p) ∈ ℝ^M_{++}`, and for every `p ∈ ℝ^M_+` with `p ≤ pbar`:
(i) `∂L(p) = d_p^{-1} ∘ (s − conv ∑_i D_i(p))` and
(ii) `0 ∈ ∂L(p) ⇔ L'(p; X) ≥ 0` for all `X ⊆ M`, where `L'(p; X)` is the derivative along
`d_p ∘ χ_X`. -/
def SolvesProblem62 (mk : Market N M) (pbar : M → ℝ) (L : (M → ℝ) → ℝ)
    (d : (M → ℝ) → M → ℝ) : Prop :=
  IsPolyhedralConvex L ∧ (∀ p : M → ℝ, (∀ j, 0 ≤ p j) → 0 ≤ L p) ∧
    (∀ p : M → ℝ, (∀ j, 0 ≤ p j) → ∀ j, 0 < d p j) ∧
    ∀ p : M → ℝ, (∀ j, 0 ≤ p j) → p ≤ pbar →
      subdiff L p = (fun y : M → ℝ => fun j => (d p j)⁻¹ * ((mk.s j : ℝ) - y j)) ''
          demandSumHull mk p ∧
        (0 ∈ subdiff L p ↔ ∀ X : Finset M, 0 ≤ dirDeriv L p (fun j => d p j * chiR X j))

/-- The scaled Lyapunov function `L̃` of (17) (p. 23). -/
noncomputable def scaledLyapunov (mk : Market N M) (α : N → ℝ) (β : M → ℝ) (p : M → ℝ) : ℝ :=
  (∑ i, finMax (boxFin mk.s) (fun x => mk.v i x / α i - ∑ j, β j * p j * (x j : ℝ))) +
    ∑ j, β j * p j * (mk.s j : ℝ)

/-- Definition 6.7 (p. 24): `g` is scaled polyhedral L♮-convex with respect to `τ ∈ ℝ^M_{++}`. -/
def IsScaledPolyhedralLNatConvex (g : (M → ℝ) → WithTop ℝ) (τ : M → ℝ) : Prop :=
  (∀ j, 0 < τ j) ∧ (∃ p : M → ℝ, (∀ j, 0 ≤ p j) ∧ g p ≠ ⊤) ∧
    (∃ (k : ℕ) (C : Fin k → M → ℝ) (a b : Fin k → ℝ), ∀ (p : M → ℝ) (K : ℝ),
      ((∀ j, 0 ≤ p j) ∧ g p ≤ (K : WithTop ℝ)) ↔ ∀ r, ∑ j, C r j * p j + a r * K ≤ b r) ∧
    ∀ p p' : M → ℝ, (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ p' j) → g p ≠ ⊤ → g p' ≠ ⊤ →
      ∀ lam : ℝ, 0 ≤ lam →
        g ((p - lam • τ) ⊔ p') + g (p ⊓ (p' + lam • τ)) ≤ g p + g p'

end FrictionAuction


