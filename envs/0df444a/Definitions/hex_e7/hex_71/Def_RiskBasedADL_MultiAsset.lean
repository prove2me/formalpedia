-- Prove2me | Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
-- name    : RiskBasedADL_MultiAsset
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:16.810647+00:00
-- url     : https://prove2.me/theorems/e771dfa1-f5a7-536e-90f1-3fb62c51c51b
-- title:
--   Multi-asset cross-margin model: directional bounds (11), $X$, $Y_i$, shortfall, Assumptions 3.1–3.3, problem (15), $\phi_i$, $X_i(\lambda)$, $g$, $\partial g$
-- statement:
--   **Section 3.1 (pp. 18–20).** There are $d$ assets and $n$ accounts. Account $i$ has signed positions $q_i\in\mathbb R^d$, entry prices $p^{(e)}_i$ and margin $m_i\ge0$. The reference prices are $p_\tau\in\mathbb R^d$ and the reduction is $Q\in\mathbb R^d$.
--
--   - Directional bounds (11): $l^k_i=0$ if $Q^k\ge0$, else $\min(0,q^k_i)$; $u^k_i=\max(0,q^k_i)$ if $Q^k>0$, else $0$.
--   - $X=\{x:\sum_ix_i=Q,\ l\le x\le u\}$ and the boxes $Y_i$ (17).
--   - $E_i=q_i^\top(p^{(e)}_i-p_\tau)+m_i$, equity $e_i(x_i,p)=q_i^\top(p^{(e)}_i-p)-x_i^\top(p_\tau-p)+m_i$, shortfall $\sigma_i=(-e_i)_+$ and loss $L=\sum_i\sigma_i$.
--
--   Assumptions:
--   - **3.1:** $Q^k\in[\sum_i\min(0,q^k_i),\sum_i\max(0,q^k_i)]$.
--   - **3.2:** $E_i>0$.
--   - **3.3:** $p_T$ is integrable.
--
--   **Problem (15):** minimize $\mathbb E[L(x,p_T)]$ over $X$.
--
--   **Dual objects (p. 21):**
--   - $\phi_i(\lambda)=\min_{x_i\in Y_i}\{\mathbb E\sigma_i(x_i,p_T)+\lambda^\top x_i\}$ and the best responses $X_i(\lambda)$;
--   - $g(\lambda)=-\lambda^\top Q+\sum_i\phi_i(\lambda)$;
--   - the superdifferential $\partial g(\lambda)=\{s: g(\mu)\le g(\lambda)+s^\top(\mu-\lambda)\ \forall\mu\}$.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Section 3.1–3.2, eqs. (11)–(20), pp. 18–21

import Mathlib

open MeasureTheory

namespace RiskBasedADL

/-- **The multi-asset cross-margin ADL model** (Campbell–Hey–Moallemi–Nutz, *Risk-Based
Auto-Deleveraging*, arXiv:2603.15963v2, Section 3.1, pp. 18–19): `d` assets (`Fin d`), `n`
accounts (`Fin n`); account `i` holds the signed position vector `qᵢ ∈ ℝᵈ` (`qᵢᵏ > 0` short,
`< 0` long), entry prices `p^(e)_i ∈ ℝᵈ` and margin `mᵢ ≥ 0`; the reference prices are `pτ ∈ ℝᵈ`
and the aggregate reduction is `Q ∈ ℝᵈ`. Negative prices are allowed (footnote 6). -/
structure MultiAssetModel (n d : ℕ) where
  /-- signed positions `qᵢᵏ` -/
  q : Fin n → Fin d → ℝ
  /-- entry prices `p^(e),k_i` -/
  pe : Fin n → Fin d → ℝ
  /-- margins `mᵢ` -/
  m : Fin n → ℝ
  /-- reference prices `pτ` -/
  pτ : Fin d → ℝ
  /-- aggregate reduction `Q` -/
  Q : Fin d → ℝ
  m_nonneg : ∀ i, 0 ≤ m i

namespace MultiAssetModel

variable {n d : ℕ} (M : MultiAssetModel n d)

/-- Lower directional bound `lᵢᵏ` (eq. (11), p. 19): `0` if `Qᵏ ≥ 0`, `min(0, qᵢᵏ)` if `Qᵏ < 0`. -/
noncomputable def lo (i : Fin n) (k : Fin d) : ℝ :=
  if 0 ≤ M.Q k then 0 else min 0 (M.q i k)

/-- Upper directional bound `uᵢᵏ` (eq. (11), p. 19): `max(0, qᵢᵏ)` if `Qᵏ > 0`, `0` if `Qᵏ ≤ 0`. -/
noncomputable def up (i : Fin n) (k : Fin d) : ℝ :=
  if 0 < M.Q k then max 0 (M.q i k) else 0

/-- Per-account box `Yᵢ = {xᵢ ∈ ℝᵈ : lᵢᵏ ≤ xᵢᵏ ≤ uᵢᵏ ∀ k}` (eq. (17), p. 21). -/
def Y (i : Fin n) : Set (Fin d → ℝ) :=
  {xi | ∀ k, M.lo i k ≤ xi k ∧ xi k ≤ M.up i k}

/-- Feasible set `X = {x ∈ (ℝᵈ)ⁿ : ∑ᵢ xᵢ = Q, lᵢᵏ ≤ xᵢᵏ ≤ uᵢᵏ ∀ i, k}` (p. 19). -/
def feasible : Set (Fin n → Fin d → ℝ) :=
  {x | ∑ i, x i = M.Q ∧ ∀ i, x i ∈ M.Y i}

/-- Equity at the ADL time `Eᵢ = qᵢᵀ(p^(e)_i − pτ) + mᵢ` (p. 19). -/
def E (i : Fin n) : ℝ :=
  ∑ k, M.q i k * (M.pe i k - M.pτ k) + M.m i

/-- Post-ADL equity `eᵢ(xᵢ, p) = qᵢᵀ(p^(e)_i − p) − xᵢᵀ(pτ − p) + mᵢ` (p. 19); equivalently
`Eᵢ + (qᵢ − xᵢ)ᵀ(pτ − p)` (eq. (12)). -/
def equity (i : Fin n) (xi p : Fin d → ℝ) : ℝ :=
  ∑ k, M.q i k * (M.pe i k - p k) - ∑ k, xi k * (M.pτ k - p k) + M.m i

/-- Shortfall `σᵢ(xᵢ, p) = (−eᵢ(xᵢ, p))₊` (eq. (13), p. 19). -/
def shortfall (i : Fin n) (xi p : Fin d → ℝ) : ℝ :=
  max (-(M.equity i xi p)) 0

/-- Total loss `L(x, p) = ∑ᵢ σᵢ(xᵢ, p)` (p. 19). -/
def loss (x : Fin n → Fin d → ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i, M.shortfall i (x i) p

/-- **Assumption 3.1** (Feasibility, p. 19):
`Qᵏ ∈ [∑ᵢ min(0, qᵢᵏ), ∑ᵢ max(0, qᵢᵏ)]` for every `k`. -/
def Assumption31 : Prop :=
  ∀ k, M.Q k ∈ Set.Icc (∑ i, min 0 (M.q i k)) (∑ i, max 0 (M.q i k))

/-- **Assumption 3.2** (Solvency, p. 19): `Eᵢ > 0` for all `i`. -/
def Assumption32 : Prop :=
  ∀ i, 0 < M.E i

/-- **Assumption 3.3** (p. 20): the random price vector `p_T` is integrable. -/
def Assumption33 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → Fin d → ℝ) : Prop :=
  Integrable pT P

/-- Per-account expected shortfall `fᵢ(xᵢ) = E[σᵢ(xᵢ, p_T)]` (eq. (16), p. 20; Appendix B.2). -/
noncomputable def perAccount {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (pT : Ω → Fin d → ℝ) (i : Fin n) (xi : Fin d → ℝ) : ℝ :=
  ∫ ω, M.shortfall i xi (pT ω) ∂P

/-- Expected loss `E[L(x, p_T)]`, the objective of (15) (p. 20).

**Formalization Note** `0 ≤ L(x, p) ≤ ∑ᵢ |eᵢ(xᵢ, p)|` and `eᵢ(xᵢ, ·)` is affine, so under
Assumption 3.3 `L(x, p_T)` is dominated by an integrable function, so the Bochner integral is the genuine expectation. -/
noncomputable def objective {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (pT : Ω → Fin d → ℝ) (x : Fin n → Fin d → ℝ) : ℝ :=
  ∫ ω, M.loss x (pT ω) ∂P

/-- `x` **is an optimal allocation for (15)** (p. 20). -/
def IsOptimal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) : Prop :=
  x ∈ M.feasible ∧ ∀ y ∈ M.feasible, M.objective P pT x ≤ M.objective P pT y

/-- Per-account value function `ϕᵢ(λ) = min_{xᵢ ∈ Yᵢ} {E[σᵢ(xᵢ, p_T)] + λᵀxᵢ}` (eq. (18), p. 21).

**Formalization Note** Written as `sInf` of the values over `Yᵢ`; `Yᵢ` is a nonempty box
(`0 ∈ Yᵢ`) and the values are bounded below (`σᵢ ≥ 0`, `λᵀxᵢ` bounded on the box), so it is the
infimum, attained under Assumption 3.3. -/
noncomputable def phi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → Fin d → ℝ)
    (i : Fin n) (lam : Fin d → ℝ) : ℝ :=
  sInf ((fun xi => M.perAccount P pT i xi + ∑ k, lam k * xi k) '' M.Y i)

/-- Best-response correspondence `Xᵢ(λ) = argmin_{xᵢ ∈ Yᵢ} {E[σᵢ(xᵢ, p_T)] + λᵀxᵢ}`
(eq. (19), p. 21). -/
def bestResp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → Fin d → ℝ)
    (i : Fin n) (lam : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {xi | xi ∈ M.Y i ∧ ∀ yi ∈ M.Y i,
    M.perAccount P pT i xi + ∑ k, lam k * xi k ≤ M.perAccount P pT i yi + ∑ k, lam k * yi k}

/-- Dual function `g(λ) = −λᵀQ + ∑ᵢ ϕᵢ(λ)` (p. 21). -/
noncomputable def dualFn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → Fin d → ℝ)
    (lam : Fin d → ℝ) : ℝ :=
  -(∑ k, lam k * M.Q k) + ∑ i, M.phi P pT i lam

end MultiAssetModel

/-- The **superdifferential** of a function `g : ℝᵈ → ℝ` at `λ`: all `s` with
`g(µ) ≤ g(λ) + sᵀ(µ − λ)` for every `µ` (the supergradient set `∂g(λ)` of the concave dual
function, Proposition 3.4 (iii), p. 21). -/
def superdiff {d : ℕ} (g : (Fin d → ℝ) → ℝ) (lam : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {s | ∀ mu : Fin d → ℝ, g mu ≤ g lam + ∑ k, s k * (mu k - lam k)}

end RiskBasedADL


