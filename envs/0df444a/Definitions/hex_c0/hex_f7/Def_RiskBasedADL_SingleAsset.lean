-- Prove2me | Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
-- name    : RiskBasedADL_SingleAsset
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:08.402323+00:00
-- url     : https://prove2.me/theorems/c0f7f1ca-cd78-5a1a-830c-61e9348e0dfe
-- title:
--   Single-asset isolated-margin model: equity, shortfall, loss, leverage, feasible set $X$, Assumptions 2.1–2.2, problem (7)
-- statement:
--   **Model (Section 2, p. 7).** An exposure of $Q>0$ units is absorbed at the price $p_\tau>0$ by short accounts $i=1,\dots,n$ with position $q_i>0$, entry price $p^{(e)}_i$ and margin $m_i\ge 0$.
--
--   - Equity $e_i(x_i,p)=q_i(p^{(e)}_i-p)-x_i(p_\tau-p)+m_i$ and $E_i=e_i(x_i,p_\tau)=q_i(p^{(e)}_i-p_\tau)+m_i$ (eq. (1)).
--   - Shortfall $\sigma_i(x_i,p)=(-e_i(x_i,p))_+$ and loss $L(x,p)=\sum_i\sigma_i(x_i,p)$ (eqs. (2)–(3)).
--   - Leverage $\ell_i(x_i)=p_\tau(q_i-x_i)/E_i$ (eq. (4)).
--   - Feasible set $X=\{x:\sum_i x_i=Q,\ 0\le x_i\le q_i\}$.
--
--   **Assumption 2.1:** $Q<\sum_i q_i$. **Assumption 2.2:** $E_i>0$ for all $i$.
--
--   Further objects:
--   - $y_i(t)=(q_i-(E_i/p_\tau)t)_+$ and $G(t)=\sum_i y_i(t)$ (p. 41);
--   - the minimax problem (7), $\min_{x\in X}\max_i \ell_i(x_i)$;
--   - the threshold rule (c) and the pointwise-minimizer property (d) of Theorem 2.4;
--   - the pre-ADL leverage $\ell_i(p)=p\,q_i/E_i(p)$, $E_i(p)=q_i(p^{(e)}_i-p)+m_i$ (Proposition 2.5).
--
--   **Formalization Note** Accounts are indexed by `Fin n`. Maxima over accounts are `⨆ i`, which is the maximum because Assumption 2.1 and $Q>0$ force $n\ge 1$.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Section 2, pp. 7–11

import Mathlib

namespace RiskBasedADL

/-- **The single-asset isolated-margin ADL model** (Campbell–Hey–Moallemi–Nutz, *Risk-Based
Auto-Deleveraging*, arXiv:2603.15963v2, Section 2, p. 7). An aggregate exposure of `Q > 0` units
must be absorbed at the execution price `pτ > 0` by the short accounts `i = 1, …, n` (indexed by
`Fin n`); account `i` has position `qᵢ > 0`, entry price `p^(e)_i ∈ ℝ` and margin `mᵢ ≥ 0`. These
are the standing conditions of p. 7 ("an aggregate exposure of size `Q > 0`", "`pτ > 0`",
"`qᵢ > 0`", "`mᵢ ≥ 0`"). Assumptions 2.1 and 2.2 are separate predicates. -/
structure SingleAssetModel (n : ℕ) where
  /-- execution price `pτ` -/
  pτ : ℝ
  /-- aggregate quantity `Q` to be absorbed -/
  Q : ℝ
  /-- short position sizes `qᵢ` -/
  q : Fin n → ℝ
  /-- entry prices `p^(e)_i` -/
  pe : Fin n → ℝ
  /-- posted margins `mᵢ` -/
  m : Fin n → ℝ
  pτ_pos : 0 < pτ
  Q_pos : 0 < Q
  q_pos : ∀ i, 0 < q i
  m_nonneg : ∀ i, 0 ≤ m i

namespace SingleAssetModel

variable {n : ℕ} (M : SingleAssetModel n)

/-- Post-ADL equity `eᵢ(xᵢ, p) = qᵢ (p^(e)_i − p) − xᵢ (pτ − p) + mᵢ` (p. 7). -/
def equity (i : Fin n) (x p : ℝ) : ℝ :=
  M.q i * (M.pe i - p) - x * (M.pτ - p) + M.m i

/-- Equity at the ADL time `Eᵢ = eᵢ(xᵢ, pτ) = qᵢ (p^(e)_i − pτ) + mᵢ` (eq. (1), p. 7). -/
def E (i : Fin n) : ℝ :=
  M.q i * (M.pe i - M.pτ) + M.m i

/-- Per-account shortfall `σᵢ(xᵢ, p) = (−eᵢ(xᵢ, p))₊` (eq. (3), p. 8). -/
def shortfall (i : Fin n) (x p : ℝ) : ℝ :=
  max (-(M.equity i x p)) 0

/-- Total exchange loss `L(x, p) = ∑ᵢ (−eᵢ(xᵢ, p))₊` (eq. (2), p. 8). -/
def loss (x : Fin n → ℝ) (p : ℝ) : ℝ :=
  ∑ i, M.shortfall i (x i) p

/-- Post-ADL leverage `ℓᵢ(xᵢ) = pτ (qᵢ − xᵢ) / Eᵢ` (eq. (4), p. 8). -/
noncomputable def lev (i : Fin n) (x : ℝ) : ℝ :=
  M.pτ * (M.q i - x) / M.E i

/-- Feasible set `X = {x ∈ ℝⁿ : ∑ xᵢ = Q, 0 ≤ xᵢ ≤ qᵢ}` (p. 7). -/
def feasible : Set (Fin n → ℝ) :=
  {x | ∑ i, x i = M.Q ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M.q i}

/-- **Assumption 2.1** (Feasibility, p. 7): `Q < ∑ᵢ qᵢ`. -/
def Assumption21 : Prop :=
  M.Q < ∑ i, M.q i

/-- **Assumption 2.2** (Solvency at the ADL time, p. 8): `Eᵢ > 0` for all `i`. -/
def Assumption22 : Prop :=
  ∀ i, 0 < M.E i

/-- Minimal buyback under the leverage cap `t`: `yᵢ(t) = (qᵢ − (Eᵢ/pτ) t)₊` (Section A.1.2,
p. 41); `y(t)` is the vector `(y₁(t), …, yₙ(t))`. The water-filling rule of Theorem 2.4 is
`x⋆ = y(t⋆)`. -/
noncomputable def yCap (t : ℝ) : Fin n → ℝ :=
  fun i => max (M.q i - M.E i / M.pτ * t) 0

/-- Aggregate deleveraging demand `G(t) = ∑ᵢ (qᵢ − (Eᵢ/pτ) t)₊` (eq. (8), p. 10, and p. 42).
It is defined for every real `t`; Theorem 2.4 speaks of the unique real root of `G(t) = Q`. -/
noncomputable def G (t : ℝ) : ℝ :=
  ∑ i, M.yCap t i

/-- `maxᵢ ℓᵢ(0)`, the largest initial leverage.

**Formalization Note** Written as `⨆ i` over the finite index `Fin n`; it is the maximum whenever
`n ≥ 1`, which Assumption 2.1 together with `Q > 0` forces. -/
noncomputable def maxLev0 : ℝ :=
  ⨆ i, M.lev i 0

/-- `maxᵢ ℓᵢ(xᵢ)`, the maximal post-ADL leverage of an allocation (the objective of (7), p. 10).
Same `⨆` convention as `maxLev0`. -/
noncomputable def maxLev (x : Fin n → ℝ) : ℝ :=
  ⨆ i, M.lev i (x i)

/-- `x` **solves the minimax leverage problem (7)** (p. 10): `x ∈ X` and
`maxᵢ ℓᵢ(xᵢ) ≤ maxᵢ ℓᵢ(yᵢ)` for every `y ∈ X`. -/
def SolvesMinimax (x : Fin n → ℝ) : Prop :=
  x ∈ M.feasible ∧ ∀ y ∈ M.feasible, M.maxLev x ≤ M.maxLev y

/-- `x` **is a threshold rule on leverage** (Theorem 2.4 (c), p. 10): there is
`t ∈ [0, maxᵢ ℓᵢ(0)]` with `xᵢ > 0 ⟹ ℓᵢ(xᵢ) = t` and `xᵢ = 0 ⟹ ℓᵢ(0) ≤ t`. -/
def IsThresholdRule (x : Fin n → ℝ) : Prop :=
  ∃ t ∈ Set.Icc 0 M.maxLev0, ∀ i, (0 < x i → M.lev i (x i) = t) ∧ (x i = 0 → M.lev i 0 ≤ t)

/-- `x` **is a simultaneous pointwise minimizer of realized loss** (Theorem 2.4 (d), p. 10):
`L(x, p) ≤ L(y, p)` for all `y ∈ X` and all `p ∈ ℝ`. -/
def IsPointwiseMinimizer (x : Fin n → ℝ) : Prop :=
  ∀ y ∈ M.feasible, ∀ p : ℝ, M.loss x p ≤ M.loss y p

/-- Pre-ADL equity of account `i` at price `p`: `Eᵢ(p) = qᵢ (p^(e)_i − p) + mᵢ`
(Proposition 2.5, p. 11). -/
def EAt (i : Fin n) (p : ℝ) : ℝ :=
  M.q i * (M.pe i - p) + M.m i

/-- Pre-ADL leverage of account `i` at price `p`: `ℓᵢ(p) = p qᵢ / Eᵢ(p)` (Proposition 2.5,
p. 11). -/
noncomputable def levAt (i : Fin n) (p : ℝ) : ℝ :=
  p * M.q i / M.EAt i p

end SingleAssetModel

end RiskBasedADL


