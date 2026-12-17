-- Prove2me | Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
-- name    : FrictionAuction_Market
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:40.041736+00:00
-- url     : https://prove2.me/theorems/623af077-3d20-53ac-a899-6fc616b76a7a
-- title:
--   Market with frictions, demand sets, rank and requirement functions, over-/under-demand, equilibrium
-- statement:
--   A **market** has buyers $N$ ($|N|\ge2$), goods $M$, supply $s\in\mathbb Z^M_+$, valuations $v_i$ and payment functions $q_{ij}$ (Section 2.1, p. 5):
--
--   1. $v_i$ on $[0,s]_{\mathbb Z}=\{x\in\mathbb Z^M_+:0\le x\le s\}$ is nonnegative, normalized ($v_i(0)=0$), monotone and **M$^\natural$-concave** (Definition 2.1; the published `MNaturalConcave` of $v_i$ extended by $-\infty$ off the box).
--   2. $q_{ij}$ is continuous, strictly increasing on $[0,\infty)$, $q_{ij}(0)=0$, piecewise-linear with finitely many pieces (footnote 4), and for every good with $s_j\ge1$ some $\kappa\ge0$ has $q_{ij}(\kappa)=v_i(\chi_j)$. $q'_{ij}(t)$ is the right derivative.
--   3. Utility $u_i(x;p)=v_i(x)-\sum_j q_{ij}(p_j)x_j$; demand set $D_i(p)=\arg\max_{x\in[0,s]_{\mathbb Z}}u_i(x;p)$; $\check D_i(p)$, $\hat D_i(p)$ its minimal and maximal elements.
--   4. $\check\rho_i(X;p)=\max\{x(X):x\in\check D_i(p)\}$, $\hat\rho_i(X;p)=\max\{x(X):x\in\hat D_i(p)\}$ (eq. (1)), $\mu_i(X;p)=\min\{x(X):x\in D_i(p)\}$; $\check\rho,\hat\rho$ their sums over buyers.
--   5. Over-demand $O(X;p)=\sum_i\mu_i(X;p)-s(X)$ (eq. (3)), under-demand $U(X;p)=\hat\rho(X;p)-s(X)$; $X^*(p)$ is the **minimal maximally over-demanded set**: a maximizer of $O(\cdot;p)$ contained in every maximizer.
--   6. $p\in\mathbb R^M_+$ is an **equilibrium price vector** (Definition 2.2) if some $x_i\in D_i(p)$ have $\sum_i x_i=s$; the **minimum** one is below every equilibrium price vector.
--   7. $\operatorname{supp}^+(d)=\{j:d_j>0\}$, and **Assumption 4.1**: $q'_{ij}(t)=\alpha_i\beta_j$ for all $t\ge0$ with $\alpha,\beta>0$.
--
--   **Formalization Note** The paper's condition $q_{ij}(\kappa)=v_i(\chi_j)$ is required for goods with $s_j\ge1$ only: for $s_j=0$, $\chi_j\notin[0,s]_{\mathbb Z}$ and $v_i(\chi_j)$ is undefined. Maxima and minima over demand sets are over nonempty finite sets (the box is finite and contains $0$).
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Section 2.1 (p. 5), Definitions 2.1–2.2 (p. 5), eq. (1) (p. 6), Section 2.3 (pp. 7–8), Assumption 4.1 (p. 14)

import Mathlib
import Definitions.hex_e9.hex_f5.Def_FrictionAuction_Polymatroid
import Definitions.hex_9d.hex_a1.Def_DiscreteConvex_EconomicEquilibrium_MNaturalConcave

namespace FrictionAuction

/-!
# The market with frictions, demand, over- and under-demand, Walrasian equilibrium

Oki and Sato, arXiv:2604.10563v3: the model (Section 2.1, p. 5), Definition 2.1 (M♮-concavity,
p. 5), Definition 2.2 (Walrasian equilibrium, p. 5), the minimal and maximal demand sets and their
rank functions (eq. (1), p. 6), the requirement, over-demand and under-demand functions and the
minimal maximally over-demanded set (Section 2.3, pp. 7–8), and Assumption 4.1 (p. 14).

**Formalization Note.**
* Buyers form a finite type `N` with `2 ≤ |N|` (the paper's `n ≥ 2`), goods a finite type `M`.
  Bundles are `M → ℤ`, prices `M → ℝ`; the box `[0, s]_ℤ` is `box s`. Theorems quantify over
  prices in `ℝ^M_+` explicitly.
* A valuation `v_i` is a function `(M → ℤ) → ℝ` of which only the values on `[0, s]_ℤ` matter;
  it is nonnegative, normalized, monotone on the box, and M♮-concave in the sense of
  Definition 2.1: the published `DiscreteConvex.EconomicEquilibrium.MNaturalConcave` applied to
  the extension of `v_i` by `−∞` (`⊥`) off the box. For `x, x'` in the box and
  `j ∈ supp⁺(x − x')`, `k ∈ supp⁻(x − x') ∪ {0}`, the points `x − χ_j + χ_k`, `x' + χ_j − χ_k`
  stay in the box, so this is exactly Definition 2.1 (the published definition also asks for a
  nonempty domain, which holds since `0` is in the box).
* A payment function `q_ij : ℝ_+ → ℝ_+` is a function `ℝ → ℝ` that is continuous and strictly
  increasing on `[0, ∞)`, with `q_ij(0) = 0`, and piecewise-linear with finitely many pieces
  (footnote 4, p. 5): breakpoints `0 = b_0 < b_1 < ⋯ < b_K` with `q_ij` affine on each
  `[b_k, b_{k+1}]` and on `[b_K, ∞)`. Its right derivative `q'_ij(t)` is
  `derivWithin q_ij (Set.Ici t) t`.
* The paper assumes "for each i and j there exists κ ∈ ℝ_+ with q_ij(κ) = v_i(χ_j)". This needs
  `χ_j ∈ [0, s]_ℤ`, i.e. `s_j ≥ 1`; it is required only for goods with `s_j ≥ 1` (for `s_j = 0`
  the paper's condition is not defined).
* `demand`, `minDemand`, `maxDemand` are `D_i(p)`, `Ď_i(p)`, `D̂_i(p)`; `rankMin`, `rankMax`
  are `ρ̌_i(X; p) = max{x(X) : x ∈ Ď_i(p)}` and `ρ̂_i(X; p) = max{x(X) : x ∈ D̂_i(p)}` (eq. (1));
  `req` is `µ_i(X; p) = min{x(X) : x ∈ D_i(p)}`. Maxima and minima run over the finite box
  filtered by membership; the demand set is nonempty because the box is finite and nonempty, so
  the junk value of `finMax`/`finMin` is never used.
* `IsMinMaxOverDemanded mk p X`: `X` maximizes `O(·; p)` and is contained in every maximizer
  (the unique minimal maximizer `X*(p)`).
-/

open Finset

/-- The discrete interval `[0, s]_ℤ = {x ∈ ℤ^M_+ : 0 ≤ x ≤ s}` (p. 5). -/
def box {M : Type} (s : M → ℤ) : Set (M → ℤ) := {x | ∀ j, 0 ≤ x j ∧ x j ≤ s j}

/-- `[0, s]_ℤ` as a finite set. -/
noncomputable def boxFin {M : Type} [Fintype M] [DecidableEq M] (s : M → ℤ) : Finset (M → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc 0 (s j)

open Classical in
/-- Definition 2.1 (p. 5): `v` is M♮-concave on `[0, s]_ℤ`, i.e. its extension by `−∞` off the box
satisfies the exchange axiom (published `DiscreteConvex.EconomicEquilibrium.MNaturalConcave`). -/
def IsMNatConcaveOnBox {M : Type} [Fintype M] [DecidableEq M] (s : M → ℤ)
    (v : (M → ℤ) → ℝ) : Prop :=
  DiscreteConvex.EconomicEquilibrium.MNaturalConcave
    (fun x => if x ∈ box s then ((v x : ℝ) : WithBot ℝ) else ⊥)

/-- Piecewise-linear with finitely many pieces on `[0, ∞)` (p. 5 and footnote 4): breakpoints
`0 = b_0 < ⋯ < b_K`, and on `[b_k, b_{k+1}]` (on `[b_K, ∞)` for the last piece) `q` is affine. -/
def IsPiecewiseLinear (q : ℝ → ℝ) : Prop :=
  ∃ (K : ℕ) (b a c : Fin (K + 1) → ℝ), b 0 = 0 ∧ StrictMono b ∧
    ∀ (k : Fin (K + 1)) (t : ℝ), b k ≤ t →
      (∀ h : k.val + 1 < K + 1, t ≤ b ⟨k.val + 1, h⟩) → q t = a k * t + c k

/-- The right derivative `q'(t)` (p. 5). -/
noncomputable def rderiv (q : ℝ → ℝ) (t : ℝ) : ℝ := derivWithin q (Set.Ici t) t

/-- A market with frictions (Section 2.1, p. 5), with all standing assumptions. -/
structure Market (N M : Type) [Fintype N] [Fintype M] [DecidableEq M] where
  /-- supply `s ∈ ℤ^M_+` -/
  s : M → ℤ
  /-- valuations `v_i` (only their values on `[0, s]_ℤ` matter) -/
  v : N → (M → ℤ) → ℝ
  /-- payment functions `q_ij` -/
  q : N → M → ℝ → ℝ
  two_le_card : 2 ≤ Fintype.card N
  s_nonneg : ∀ j, 0 ≤ s j
  v_nonneg : ∀ i, ∀ x ∈ box s, 0 ≤ v i x
  v_zero : ∀ i, v i 0 = 0
  v_mono : ∀ i, ∀ x ∈ box s, ∀ y ∈ box s, x ≤ y → v i x ≤ v i y
  v_mnat : ∀ i, IsMNatConcaveOnBox s (v i)
  q_zero : ∀ i j, q i j 0 = 0
  q_cont : ∀ i j, ContinuousOn (q i j) (Set.Ici 0)
  q_strictMono : ∀ i j, StrictMonoOn (q i j) (Set.Ici 0)
  q_pl : ∀ i j, IsPiecewiseLinear (q i j)
  q_reach : ∀ i j, 1 ≤ s j →
    ∃ κ : ℝ, 0 ≤ κ ∧ q i j κ = v i (DiscreteConvex.MConvexFunctions.CharVec j)

variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq M]

/-- Utility `u_i(x; p) = v_i(x) − ∑_j q_ij(p_j) x_j` (p. 5). -/
def utility (mk : Market N M) (i : N) (x : M → ℤ) (p : M → ℝ) : ℝ :=
  mk.v i x - ∑ j, mk.q i j (p j) * (x j : ℝ)

/-- Demand set `D_i(p) = argmax_{x ∈ [0,s]_ℤ} u_i(x; p)` (p. 5). -/
def demand (mk : Market N M) (i : N) (p : M → ℝ) : Set (M → ℤ) :=
  {x | x ∈ box mk.s ∧ ∀ y ∈ box mk.s, utility mk i y p ≤ utility mk i x p}

/-- Minimal demand set `Ď_i(p)`: elements of `D_i(p)` with no `x' ∈ D_i(p)`, `x' ⪇ x` (p. 6). -/
def minDemand (mk : Market N M) (i : N) (p : M → ℝ) : Set (M → ℤ) :=
  {x | x ∈ demand mk i p ∧ ∀ y ∈ demand mk i p, y ≤ x → y = x}

/-- Maximal demand set `D̂_i(p)`: elements of `D_i(p)` with no `x' ∈ D_i(p)`, `x' ⪈ x` (p. 6). -/
def maxDemand (mk : Market N M) (i : N) (p : M → ℝ) : Set (M → ℤ) :=
  {x | x ∈ demand mk i p ∧ ∀ y ∈ demand mk i p, x ≤ y → y = x}

open Classical in
/-- `ρ̌_i(X; p) = max{x(X) : x ∈ Ď_i(p)}` (eq. (1), p. 6). -/
noncomputable def rankMin (mk : Market N M) (i : N) (X : Finset M) (p : M → ℝ) : ℤ :=
  finMax ((boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)) (fun x => setSum x X)

open Classical in
/-- `ρ̂_i(X; p) = max{x(X) : x ∈ D̂_i(p)}` (eq. (1), p. 6; p. 7). -/
noncomputable def rankMax (mk : Market N M) (i : N) (X : Finset M) (p : M → ℝ) : ℤ :=
  finMax ((boxFin mk.s).filter (fun x => x ∈ maxDemand mk i p)) (fun x => setSum x X)

open Classical in
/-- Requirement `µ_i(X; p) = min{x(X) : x ∈ D_i(p)}` (p. 7). -/
noncomputable def req (mk : Market N M) (i : N) (X : Finset M) (p : M → ℝ) : ℤ :=
  finMin ((boxFin mk.s).filter (fun x => x ∈ demand mk i p)) (fun x => setSum x X)

/-- `ρ̌(X; p) = ∑_i ρ̌_i(X; p)` (p. 7). -/
noncomputable def rankMinTot (mk : Market N M) (X : Finset M) (p : M → ℝ) : ℤ :=
  ∑ i, rankMin mk i X p

/-- `ρ̂(X; p) = ∑_i ρ̂_i(X; p)` (p. 8). -/
noncomputable def rankMaxTot (mk : Market N M) (X : Finset M) (p : M → ℝ) : ℤ :=
  ∑ i, rankMax mk i X p

/-- Over-demand `O(X; p) = ∑_i µ_i(X; p) − s(X)` (eq. (3), p. 7). -/
noncomputable def overDemand (mk : Market N M) (X : Finset M) (p : M → ℝ) : ℤ :=
  ∑ i, req mk i X p - setSum mk.s X

/-- Under-demand `U(X; p) = ρ̂(X; p) − s(X)` (p. 8). -/
noncomputable def underDemand (mk : Market N M) (X : Finset M) (p : M → ℝ) : ℤ :=
  rankMaxTot mk X p - setSum mk.s X

/-- `X` is the minimal maximally over-demanded set `X*(p)`: a maximizer of `O(·; p)` contained
in every maximizer (p. 7). -/
def IsMinMaxOverDemanded (mk : Market N M) (p : M → ℝ) (X : Finset M) : Prop :=
  (∀ Y : Finset M, overDemand mk Y p ≤ overDemand mk X p) ∧
    ∀ Y : Finset M, (∀ Z : Finset M, overDemand mk Z p ≤ overDemand mk Y p) → X ⊆ Y

/-- `p` is an equilibrium price vector (Definition 2.2, p. 5): `p ∈ ℝ^M_+` and some allocation
`x_i ∈ D_i(p)` clears the market, `∑_i x_i = s`. -/
def IsEquilibriumPrice (mk : Market N M) (p : M → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∃ x : N → M → ℤ, (∀ i, x i ∈ demand mk i p) ∧ ∑ i, x i = mk.s

/-- `p` is the minimum equilibrium price vector: an equilibrium price vector that is componentwise
`≤` every equilibrium price vector (p. 5, p. 13). -/
def IsMinEquilibriumPrice (mk : Market N M) (p : M → ℝ) : Prop :=
  IsEquilibriumPrice mk p ∧ ∀ p' : M → ℝ, IsEquilibriumPrice mk p' → p ≤ p'

/-- Positive support `supp⁺(d) = {j : d_j > 0}` of a real vector (p. 5). -/
noncomputable def posSupp (d : M → ℝ) : Finset M := Finset.univ.filter (fun j => 0 < d j)

/-- Assumption 4.1 (p. 14): `q'_ij(p_j) = α_i β_j` for all `i`, `j` and `p_j ∈ ℝ_+`, with
`α ∈ ℝ^N_{++}`, `β ∈ ℝ^M_{++}`. -/
def Assumption41 (mk : Market N M) (α : N → ℝ) (β : M → ℝ) : Prop :=
  (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧
    ∀ i j (t : ℝ), 0 ≤ t → rderiv (mk.q i j) t = α i * β j

end FrictionAuction


