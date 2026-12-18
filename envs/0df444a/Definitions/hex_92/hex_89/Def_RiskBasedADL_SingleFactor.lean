-- Prove2me | Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor
-- name    : RiskBasedADL_SingleFactor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:16.08054+00:00
-- url     : https://prove2.me/theorems/9289f967-bfc6-5e28-bcb5-412feb7e30eb
-- title:
--   Single-factor model (Assumption 3.6), $\psi$, factor leverage (Definition 3.7), targets $\ell^\star_i(\eta)$, budget equation (30), KKT system (66)–(69), interior-coverage graph, CPD (Definition B.7)
-- statement:
--   **Assumption 3.6 (p. 23).** $p_T=p_\tau+\epsilon v$, where $\epsilon$ has a strictly positive density on $\mathbb R$ and $\mathbb E|\epsilon|<\infty$.
--
--   **Section 3.4 objects (pp. 23–25):**
--   - $\psi(z)=\mathbb E[(\epsilon z-1)_+]$;
--   - factor leverage $\ell^{(v)}_i(x_i)=v^\top(q_i-x_i)/E_i$ (Definition 3.7);
--   - the interval $[\underline\ell_i,\bar\ell_i]=\ell^{(v)}_i(Y_i)$;
--   - the targets $\ell^\star_i(\eta)\in\arg\min_{z\in[\underline\ell_i,\bar\ell_i]}\{\psi(z)-\eta z\}$ (28);
--   - the budget equation $\sum_iE_i\ell^\star_i(\eta)=v^\top(\sum_iq_i-Q)$ (30).
--
--   **Appendix B.6 objects (pp. 68–70):**
--   - the KKT system (66)–(69);
--   - the active set $K=\{k:Q^k\neq0,v^k\neq0\}$;
--   - $F_i=\{k\in K: l^k_i<x^k_i<u^k_i\}$ and $K_{\rm int}=\bigcup_iF_i$;
--   - the interior-coverage graph (Definition B.4);
--   - **connected partial deleveraging** (Definition B.7): $K_{\rm int}(x)=K$ and the graph is connected.
--
--   **Formalization Note**
--   - $\ell^\star_i(\eta)$ is the infimum of the argmin set; Theorem 3.8 (i) states that this set is a singleton.
--   - Stationarity (69) uses the convex subdifferential of $f_i(x_i)=\mathbb E\sigma_i(x_i,p_T)$.
--   - "Connected" means that any two vertices of $K_{\rm int}$ are joined by a path; the empty vertex set counts as connected.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Assumption 3.6, Definition 3.7, eqs. (28)–(30), pp. 23–25; Appendix B.6, pp. 68–70

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset

open MeasureTheory
open scoped ENNReal

namespace RiskBasedADL

/-- **Assumption 3.6** (Single factor, arXiv:2603.15963v2, p. 23): there are `v ∈ ℝᵈ` and a scalar
random variable `ϵ` with `p_T = pτ + ϵ v`, where `ϵ` admits a strictly positive density on `ℝ`
and `E|ϵ| < ∞`.

**Formalization Note** The density is a measurable `f : ℝ → ℝ≥0∞` with `0 < f x` for every
`x ∈ ℝ` and `P.map ϵ = volume.withDensity f`; `E|ϵ| < ∞` is `Integrable ϵ P`. The identity
`p_T = pτ + ϵ v` holds pointwise. -/
def Assumption36 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (pτ v : Fin d → ℝ)
    (ϵ : Ω → ℝ) (pT : Ω → Fin d → ℝ) : Prop :=
  Measurable ϵ ∧ Integrable ϵ P ∧
    (∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∀ x, 0 < f x) ∧ P.map ϵ = volume.withDensity f) ∧
    ∀ ω, pT ω = pτ + ϵ ω • v

/-- `ψ(z) = E[(ϵ z − 1)₊]` (eq. (28), p. 24). -/
noncomputable def psi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ϵ : Ω → ℝ) (z : ℝ) : ℝ :=
  ∫ ω, max (ϵ ω * z - 1) 0 ∂P

namespace MultiAssetModel

variable {n d : ℕ} (M : MultiAssetModel n d)

/-- **Factor leverage** `ℓ^(v)_i(xᵢ) = vᵀ(qᵢ − xᵢ)/Eᵢ` (Definition 3.7, p. 23). -/
noncomputable def factorLev (v : Fin d → ℝ) (i : Fin n) (xi : Fin d → ℝ) : ℝ :=
  (∑ k, v k * (M.q i k - xi k)) / M.E i

/-- Lower end `ℓ_i` of the feasible factor-leverage interval `[ℓ_i, ℓ̄_i] = ℓ^(v)_i(Yᵢ)`
(p. 23). `Yᵢ` is a nonempty compact box and `ℓ^(v)_i` is affine, so this is the attained
minimum. -/
noncomputable def levLo (v : Fin d → ℝ) (i : Fin n) : ℝ :=
  sInf (M.factorLev v i '' M.Y i)

/-- Upper end `ℓ̄_i` of the feasible factor-leverage interval `ℓ^(v)_i(Yᵢ)` (p. 23); the attained
maximum. -/
noncomputable def levHi (v : Fin d → ℝ) (i : Fin n) : ℝ :=
  sSup (M.factorLev v i '' M.Y i)

/-- The argmin set `argmin_{z ∈ [ℓ_i, ℓ̄_i]} {ψ(z) − η z}` of eq. (28) (p. 24). -/
def targetSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ϵ : Ω → ℝ) (v : Fin d → ℝ)
    (i : Fin n) (η : ℝ) : Set ℝ :=
  {z | z ∈ Set.Icc (M.levLo v i) (M.levHi v i) ∧
    ∀ w ∈ Set.Icc (M.levLo v i) (M.levHi v i), psi P ϵ z - η * z ≤ psi P ϵ w - η * w}

/-- **The water-filling target** `ℓ⋆ᵢ(η)` of eq. (28) (p. 24): the minimizer of `ψ(z) − η z` over
`[ℓ_i, ℓ̄_i]`.

**Formalization Note** Written as `sInf` of the argmin set `targetSet`; Theorem 3.8 (i) states that
this set is the singleton `{ℓ⋆ᵢ(η)}`, so `ℓ⋆ᵢ(η)` is its unique element. -/
noncomputable def ellStar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ϵ : Ω → ℝ)
    (v : Fin d → ℝ) (i : Fin n) (η : ℝ) : ℝ :=
  sInf (M.targetSet P ϵ v i η)

/-- `η` **solves the budget equation (30)** (p. 25): `∑ᵢ Eᵢ ℓ⋆ᵢ(η) = vᵀ(∑ᵢ qᵢ − Q)`. -/
def BudgetEq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ϵ : Ω → ℝ) (v : Fin d → ℝ)
    (η : ℝ) : Prop :=
  ∑ i, M.E i * M.ellStar P ϵ v i η = ∑ k, v k * (∑ i, M.q i k - M.Q k)

/-- **The KKT system (66)–(69)** for (15) (Appendix B.6, p. 68), with `λ ∈ ℝᵈ` for the clearing
constraint, `µᵢᵏ ≥ 0` for `lᵢᵏ − xᵢᵏ ≤ 0` and `νᵢᵏ ≥ 0` for `xᵢᵏ − uᵢᵏ ≤ 0`:
(66) `∑ᵢ xᵢ = Q`, `lᵢᵏ ≤ xᵢᵏ ≤ uᵢᵏ`; (67) `µ, ν ≥ 0`; (68) `µᵢᵏ(lᵢᵏ − xᵢᵏ) = 0`,
`νᵢᵏ(xᵢᵏ − uᵢᵏ) = 0`; (69) `0 ∈ ∂fᵢ(xᵢ) + λ − µᵢ + νᵢ`, with `fᵢ(xᵢ) = E[σᵢ(xᵢ, p_T)]`.

**Formalization Note** (69) is written with the convex subdifferential of the finite convex
function `fᵢ` on `ℝᵈ`: `µᵢ − νᵢ − λ ∈ ∂fᵢ(xᵢ)`, i.e.
`fᵢ(yᵢ) ≥ fᵢ(xᵢ) + (µᵢ − νᵢ − λ)ᵀ(yᵢ − xᵢ)` for every `yᵢ ∈ ℝᵈ`. Under Assumption 3.6 `fᵢ` is
differentiable and this is the gradient equation used on p. 68. -/
def KKT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → Fin d → ℝ)
    (x : Fin n → Fin d → ℝ) (lam : Fin d → ℝ) (mu nu : Fin n → Fin d → ℝ) : Prop :=
  ∑ i, x i = M.Q ∧ (∀ i k, M.lo i k ≤ x i k ∧ x i k ≤ M.up i k) ∧
    (∀ i k, 0 ≤ mu i k ∧ 0 ≤ nu i k) ∧
    (∀ i k, mu i k * (M.lo i k - x i k) = 0 ∧ nu i k * (x i k - M.up i k) = 0) ∧
    ∀ i, ∀ yi : Fin d → ℝ,
      M.perAccount P pT i (x i) + ∑ k, (mu i k - nu i k - lam k) * (yi k - x i k) ≤
        M.perAccount P pT i yi

/-- Active assets `K = {k : Qᵏ ≠ 0, vᵏ ≠ 0}` (p. 69). -/
def activeSet (v : Fin d → ℝ) : Set (Fin d) :=
  {k | M.Q k ≠ 0 ∧ v k ≠ 0}

/-- Interior coordinates of account `i`, `Fᵢ = {k ∈ K : lᵢᵏ < xᵢᵏ < uᵢᵏ}` (p. 69). -/
def interiorCoords (v : Fin d → ℝ) (x : Fin n → Fin d → ℝ) (i : Fin n) : Set (Fin d) :=
  {k | k ∈ M.activeSet v ∧ M.lo i k < x i k ∧ x i k < M.up i k}

/-- `K_int(x) = ⋃ᵢ Fᵢ` (p. 69). -/
def Kint (v : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : Set (Fin d) :=
  ⋃ i, M.interiorCoords v x i

/-- **Interior-coverage graph** `G(x)` (Definition B.4, p. 69): an edge `{k, k'}` (`k ≠ k'`)
whenever some account has both `k` and `k'` among its interior coordinates.

**Formalization Note** `SimpleGraph.fromRel r` has an edge `k — k'` iff `k ≠ k'` and `r k k'` or
`r k' k`; here `r` is symmetric. Built on the vertex type `Fin d`; every edge has both ends in `K_int(x)`,
so the graph of Definition B.4 is its restriction to `K_int(x)`. -/
def coverGraph (v : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : SimpleGraph (Fin d) :=
  SimpleGraph.fromRel fun k k' => ∃ i, k ∈ M.interiorCoords v x i ∧ k' ∈ M.interiorCoords v x i

/-- `G(x)` **is connected** on its vertex set `K_int(x)`: any two vertices of `K_int(x)` are joined
by a path (Proposition B.5 and Definition B.7, pp. 69–70; footnote 11: a singleton is connected).

**Formalization Note** Paths of `coverGraph` only visit `K_int(x)`, so reachability in
`coverGraph` between vertices of `K_int(x)` is reachability in the induced graph. The empty vertex
set counts as connected; Proposition B.5 assumes `K_int(x) ≠ ∅` separately. -/
def CoverConnected (v : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ k ∈ M.Kint v x, ∀ k' ∈ M.Kint v x, (M.coverGraph v x).Reachable k k'

/-- **Connected partial deleveraging** (Definition B.7, p. 70): `K_int(x) = K` and the
interior-coverage graph `G(x)` is connected. -/
def CPD (v : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : Prop :=
  M.Kint v x = M.activeSet v ∧ M.CoverConnected v x

end MultiAssetModel

end RiskBasedADL


