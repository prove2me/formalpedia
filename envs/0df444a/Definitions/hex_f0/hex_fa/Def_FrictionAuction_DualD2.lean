-- Prove2me | Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2
-- name    : FrictionAuction_DualD2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:02.595153+00:00
-- url     : https://prove2.me/theorems/f0fad401-f22d-5013-8f96-087174b55c15
-- title:
--   Lexicographic problems (P2)/(D2), Algorithm 2, problem (23) and the virtual market
-- statement:
--   Values $a+\gamma b$ with the infinitesimal $\gamma$ are pairs $(a,b)\in\mathbb R\times_{\ell}\mathbb R$ ordered lexicographically (p. 15; Algorithm 2, p. 16).
--
--   1. $w_{ij}=1-\gamma\log q'_{ij}(p_j)$; $P(\check\rho_i)=P(\check\rho_i(\cdot;p))$.
--   2. **(D2)** minimizes $L(z)=\sum_i\max_{x\in P(\check\rho_i)}\sum_j(w_{ij}-z_j)x_j+\sum_j s_jz_j$ over $z\in(\mathbb R\times_\ell\mathbb R)^M$, $z\ge0$; the **unique minimal solution** is a minimizer below every minimizer.
--   3. **(P2)** maximizes $\sum_{i,j}w_{ij}x_{ij}$ over $x_i\in P(\check\rho_i)$, $\sum_ix_i\le s$.
--   4. **Algorithm 2** outputs $X^*=\{j:z^{*0}_j=1\}$ and $d^*_j=\exp(z^{*1}_j)$ on $X^*$, $0$ elsewhere, from the minimal solution $z^*=(z^{*0},z^{*1})$ of (D2).
--   5. $\tilde\rho_i=(\check\rho_i(\cdot;p))^{M\setminus X}$, the contraction (p. 11).
--   6. $L_0(z)=\sum_i\max_{x\in P(\check\rho_i)}\sum_j(1-z_j)x_j+\sum_js_jz_j$ for $z\in\mathbb R^M$ (23).
--   7. The objective of Lemma 4.10 on $X$: $\sum_i\max_{y\in[0,s]^X_{\mathbb Z}\cap P(\tilde\rho_i)}\sum_{j\in X}(w_{ij}-z'_j)y_j+\sum_{j\in X}s_jz'_j$, i.e. $\tilde v_i(y)=\sum_jw_{ij}y_j$ on $P(\tilde\rho_i)$ and $-\infty$ elsewhere.
--
--   **Formalization Note** All maxima are over finite sets containing $0$.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Section 4.2 and Algorithm 2 (pp. 15–16), Proposition 3.8 (p. 11), eq. (23) (p. 27), Section 4.4 (p. 19)

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-!
# The lexicographic problems (P2)/(D2), Algorithm 2, the unperturbed dual (23) and the virtual
market of Lemma 4.10

Oki and Sato, arXiv:2604.10563v3: Section 4.2 (pp. 15–16), Algorithm 2 (p. 16), the contraction
`ρ̃_i` (p. 11), problem (23) (p. 27) and the virtual market of Section 4.4 (p. 19).

**Formalization Note.**
* `γ` is an infinitesimal (p. 15: `a₁ + γb₁ > a₂ + γb₂` iff `a₁ > a₂` or `a₁ = a₂ ∧ b₁ > b₂`;
  Algorithm 2 represents `a + γb` by the pair `(a, b)`, p. 16). A value `a + γb` is the element
  `toLex (a, b)` of `ℝ ×ₗ ℝ` (lexicographic order, componentwise addition); an integer multiple
  `k (a + γb)` is `k • toLex (a, b) = toLex (k a, k b)`.
* `lexW mk p i j = w_ij = 1 − γ log q'_ij(p_j)`, i.e. `toLex (1, −log q'_ij(p_j))`.
* `d2Obj mk p z = L(z) = ∑_i max_{x ∈ P(ρ̌_i)} ∑_j (w_ij − z_j) x_j + ∑_j s_j z_j` for
  `z ∈ (ℝ ×ₗ ℝ)^M`; (D2) minimizes it over `z ≥ 0`. `P(ρ̌_i) = P(ρ̌_i(·; p))` is the integral
  polymatroid of Definition 2.3, enumerated by `polyFinset`; it contains `0` because
  `ρ̌_i(·; p) ≥ 0`, so the maximum is over a nonempty set.
* (P2) maximizes `∑_{i,j} w_ij x_ij` over `x_i ∈ P(ρ̌_i)` with `∑_i x_i ≤ s`.
* `IsAlg2Output mk p X d`: `z*` is the unique minimal solution of (D2) (a minimizer below every
  minimizer), `X = {j : z*⁰_j = 1}` and `d_j = exp(z*¹_j)` on `X`, `0` elsewhere (Lines 2–4).
* `contractedRank mk i p X = ρ̃_i = (ρ̌_i(·; p))^{M∖X}` (p. 11), a set function on `X`.
* `l0Obj mk p z = L₀(z)` of (23) for real `z`.
* `virtObj mk p X z'` is the objective of Lemma 4.10 (p. 19) for `z' ∈ (ℝ ×ₗ ℝ)^X`:
  `∑_i max_{y ∈ [0,s]^X_ℤ} (ṽ_i(y) − ∑_j z'_j y_j) + ∑_j s_j z'_j`, where `ṽ_i(y) = ∑_j w_ij y_j`
  on `P(ρ̃_i)` and `−∞` elsewhere; the maximum therefore runs over `[0,s]^X_ℤ ∩ P(ρ̃_i)`, which
  contains `0`.
-/

open Finset

variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq M]

/-- `w_ij = 1 − γ log q'_ij(p_j)` as the lexicographic pair `(1, −log q'_ij(p_j))` (p. 15). -/
noncomputable def lexW (mk : Market N M) (p : M → ℝ) (i : N) (j : M) : ℝ ×ₗ ℝ :=
  toLex (1, -Real.log (rderiv (mk.q i j) (p j)))

/-- The polymatroid `P(ρ̌_i(·; p))` (p. 16). -/
def polyMin (mk : Market N M) (i : N) (p : M → ℝ) : Set (M → ℤ) :=
  polymatroid (fun X => rankMin mk i X p)

/-- The objective `L(z)` of (D2) (p. 16). -/
noncomputable def d2Obj (mk : Market N M) (p : M → ℝ) (z : M → ℝ ×ₗ ℝ) : ℝ ×ₗ ℝ :=
  (∑ i, finMax (polyFinset (fun X => rankMin mk i X p))
      (fun x => ∑ j, (x j) • (lexW mk p i j - z j))) +
    ∑ j, (mk.s j) • z j

/-- Feasibility `z ∈ ℝ^M_+` in (D2) (in the lexicographic model, `z_j ≥ 0`). -/
def IsD2Feasible (z : M → ℝ ×ₗ ℝ) : Prop := ∀ j, 0 ≤ z j

/-- `z` is an optimal solution (minimizer) of (D2). -/
def IsD2Minimizer (mk : Market N M) (p : M → ℝ) (z : M → ℝ ×ₗ ℝ) : Prop :=
  IsD2Feasible z ∧ ∀ z', IsD2Feasible z' → d2Obj mk p z ≤ d2Obj mk p z'

/-- `z` is the unique minimal solution of (D2): a minimizer below every minimizer. -/
def IsD2MinimalSol (mk : Market N M) (p : M → ℝ) (z : M → ℝ ×ₗ ℝ) : Prop :=
  IsD2Minimizer mk p z ∧ ∀ z', IsD2Minimizer mk p z' → z ≤ z'

/-- Feasibility in (P2) (p. 16): `x_i ∈ P(ρ̌_i)` for all `i` and `∑_i x_i ≤ s`. -/
def IsP2Feasible (mk : Market N M) (p : M → ℝ) (x : N → M → ℤ) : Prop :=
  (∀ i, x i ∈ polyMin mk i p) ∧ ∀ j, ∑ i, x i j ≤ mk.s j

/-- The objective `∑_{i,j} w_ij x_ij` of (P2) (p. 16). -/
noncomputable def p2Obj (mk : Market N M) (p : M → ℝ) (x : N → M → ℤ) : ℝ ×ₗ ℝ :=
  ∑ i, ∑ j, (x i j) • lexW mk p i j

/-- Output `(X*, d*)` of Algorithm 2 at price `p` (p. 16). -/
def IsAlg2Output (mk : Market N M) (p : M → ℝ) (X : Finset M) (d : M → ℝ) : Prop :=
  ∃ z : M → ℝ ×ₗ ℝ, IsD2MinimalSol mk p z ∧
    X = Finset.univ.filter (fun j => (ofLex (z j)).1 = 1) ∧
    ∀ j, d j = if j ∈ X then Real.exp (ofLex (z j)).2 else 0

/-- `ρ̃_i = (ρ̌_i(·; p))^{M∖X}`, the contraction of `ρ̌_i(·; p)` by `M ∖ X`, on `X` (p. 11). -/
noncomputable def contractedRank (mk : Market N M) (i : N) (p : M → ℝ) (X : Finset M) :
    Finset X → ℤ :=
  contractRank (fun Y => rankMin mk i Y p) X

/-- The objective `L₀(z)` of (23) (p. 27), for `z ∈ ℝ^M`. -/
noncomputable def l0Obj (mk : Market N M) (p : M → ℝ) (z : M → ℝ) : ℝ :=
  (∑ i, finMax (polyFinset (fun X => rankMin mk i X p))
      (fun x => ∑ j, (1 - z j) * (x j : ℝ))) +
    ∑ j, (mk.s j : ℝ) * z j

open Classical in
/-- The objective of Lemma 4.10 (p. 19): the Lyapunov function of the virtual market on `X` with
valuations `ṽ_i` and supply `s|X`, at `z' ∈ (ℝ ×ₗ ℝ)^X`. -/
noncomputable def virtObj (mk : Market N M) (p : M → ℝ) (X : Finset M) (z' : X → ℝ ×ₗ ℝ) :
    ℝ ×ₗ ℝ :=
  (∑ i, finMax ((boxFin (fun j : X => mk.s j)).filter
        (fun y => y ∈ polymatroid (contractedRank mk i p X)))
      (fun y => ∑ j : X, (y j) • (lexW mk p i j - z' j))) +
    ∑ j : X, (mk.s j) • z' j

end FrictionAuction


