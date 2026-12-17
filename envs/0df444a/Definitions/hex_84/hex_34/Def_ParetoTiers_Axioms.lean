-- Prove2me | Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms
-- name    : ParetoTiers_Axioms
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:43:44.021495+00:00
-- url     : https://prove2.me/theorems/84345435-843d-53d3-8d56-3c2f1a259244
-- title:
--   Mean-preserving contractions and Axioms 1, 2, 3 and 3*
-- statement:
--   1. **MPC** (footnote 10). $\bar F\in\mathrm{MPC}(F)$ iff $\bar F\in\Delta([0,1])$ and $\int_0^x\bar F^{-1}(u)\,du\ge\int_0^xF^{-1}(u)\,du$ for every $x\in[0,1]$, with equality at $x=1$.
--   2. **Axiom 1** (Randomization). $F\in\mathcal F\Rightarrow\mathrm{MPC}(F)\subseteq\mathcal F$.
--   3. **Axiom 2** (Friction). For every $F\in\mathcal F$, $F\neq\delta_{Q_0}\Rightarrow E_F[Q]<Q_0$.
--   4. **Axiom 3** (Smoothness). For every $\varepsilon>0$ some $F\in\mathcal F$ has $E_F[(Q-Q_0)_+]>0$ and $\dfrac{Q_0-E_F[Q]}{E_F[(Q-Q_0)_+]}\le\varepsilon$.
--   5. **Axiom 3\*** (Generalized Smoothness). There is a continuous $\kappa:[0,1]\to\mathbb R_{++}$ with (i) for every bounded nondecreasing $h:[0,1]\to\mathbb R$ with $\int_0^1\kappa h<0$ there are $\varepsilon_n\downarrow0$ and $F_n\in\mathcal F$ with $\int_0^1\Big|\dfrac{F_n^{-1}(u)-Q_0}{\varepsilon_n}-h(u)\Big|\,du\to0$; and (ii) $G^{-1}(1)/\kappa(1)>G^{-1}(0)/\kappa(0)$. `Axiom3StarWith` states (i)–(ii) for a given $\kappa$, `Axiom3Star` is $\exists\kappa$.
--
--   **Formalization Note** $Q_0$ is always $\sup_{F\in\mathcal F}E_F[Q]$. In Axiom 3\*(i), "$\varepsilon_n\downarrow0$" is read as $\varepsilon_n>0$, strictly decreasing, $\varepsilon_n\to0$ (equivalent to $\varepsilon_n>0$, $\varepsilon_n\to0$ by passing to a subsequence); "bounded" is implied by monotonicity on $[0,1]$; the absolute value inside the integral is read from the rendered page (PDF 26); sequences start at $n=0$.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, footnote 10 and Axioms 1–3, pp. 9–10; Axiom 3*, p. 25

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework

namespace ParetoTiers

/-!
# Mean-preserving contractions and Axioms 1, 2, 3 and 3*

Kang and Dworczak, *Pareto-Improving Pricing: Why 3 Is Better Than 2*, arXiv:2609.22652v1:
`MPC(F)` (footnote 10, p. 9, PDF 10), Axiom 1 (p. 9, PDF 10), Axioms 2 and 3 (p. 10, PDF 11) and
Axiom 3* (p. 25, PDF 26).

**Formalization Note.**
* `IsMPC Fbar F` is footnote 10 verbatim: `F̄ ∈ Δ([0,1])` and
  `∫_0^x F̄⁻¹(u) du ≥ ∫_0^x F⁻¹(u) du` for every `x ∈ [0,1]`, with equality at `x = 1`. The quantiles
  are monotone, hence interval integrable, so these integrals are never Lean's junk `0`.
* Every axiom is a predicate on the feasible set `𝓕`, used only as a hypothesis; `Q0` is always
  `equityQ 𝓕`.
* Axiom 3 (S): `E_F[(Q − Q0)₊] > 0` and `(Q0 − E_F[Q]) / E_F[(Q − Q0)₊] ≤ ε`; the denominator is
  positive, so the division is the paper's.
* Axiom 3* is split as `Axiom3StarWith T 𝓕 κ` (conditions (i), (ii) for a given `κ`) and
  `Axiom3Star T 𝓕 = ∃ κ, Axiom3StarWith T 𝓕 κ`, so that Lemma 1's "choosing `κ ≡ 1`" is literal.
  `κ : [0,1] → ℝ₊₊` is a function `ℝ → ℝ` continuous and positive on `[0,1]`.
* In (i), `h : [0,1] → ℝ` is a function `ℝ → ℝ` nondecreasing on `[0,1]`; "bounded" is not a
  separate hypothesis because a nondecreasing function on `[0,1]` is bounded by `h(0)` and `h(1)`.
  "`ε_n ↓ 0`" is read as: `ε_n > 0`, strictly decreasing, `ε_n → 0` (any positive null sequence
  has a strictly decreasing subsequence, along which the convergence in (i) persists, so the
  reading is equivalent to `ε_n > 0, ε_n → 0`). The integral carries the absolute value of the
  rendered page (PDF 26): `∫_0^1 |(F_n⁻¹(u) − Q0)/ε_n − h(u)| du → 0`. Sequences are indexed by
  `ℕ` from `0` instead of `1`.
* In (ii), `G⁻¹(1)/κ(1) > G⁻¹(0)/κ(0)` with `G⁻¹ = T.Ginv` (so `G⁻¹(0) = r_`, `G⁻¹(1) = r̄`).
-/

open MeasureTheory Set Filter Topology

/-- `F̄ ∈ MPC(F)` (footnote 10, p. 9): `F̄ ∈ Δ([0,1])` and its integrated quantile function
dominates that of `F` on `[0,1]`, with equality at `1`. -/
def IsMPC (Fbar F : Measure ℝ) : Prop :=
  IsDist01 Fbar ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..x, quantile F u ≤ ∫ u in (0 : ℝ)..x, quantile Fbar u) ∧
    ∫ u in (0 : ℝ)..1, quantile Fbar u = ∫ u in (0 : ℝ)..1, quantile F u

/-- Axiom 1 (Randomization, p. 9): `F ∈ 𝓕 ⇒ MPC(F) ⊆ 𝓕`. -/
def Axiom1 (𝓕 : Set (Measure ℝ)) : Prop :=
  ∀ F ∈ 𝓕, ∀ Fbar : Measure ℝ, IsMPC Fbar F → Fbar ∈ 𝓕

/-- Axiom 2 (Friction, p. 10): every `F ∈ 𝓕` with `F ≠ δ_{Q0}` has `E_F[Q] < Q0`. -/
def Axiom2 (𝓕 : Set (Measure ℝ)) : Prop :=
  ∀ F ∈ 𝓕, F ≠ Measure.dirac (equityQ 𝓕) → mean F < equityQ 𝓕

/-- The cumulative improvement above `Q0`, `E_F[(Q − Q0)₊]`. -/
noncomputable def upside (F : Measure ℝ) (Q0 : ℝ) : ℝ :=
  ∫ x, max (x - Q0) 0 ∂F

/-- Axiom 3 (Smoothness, p. 10), condition (S): for every `ε > 0` some `F ∈ 𝓕` has
`E_F[(Q − Q0)₊] > 0` and `(Q0 − E_F[Q]) / E_F[(Q − Q0)₊] ≤ ε`. -/
def Axiom3 (𝓕 : Set (Measure ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F ∈ 𝓕, 0 < upside F (equityQ 𝓕) ∧
    (equityQ 𝓕 - mean F) / upside F (equityQ 𝓕) ≤ ε

/-- Conditions (i) and (ii) of Axiom 3* (Generalized Smoothness, p. 25) for a given
`κ : [0,1] → ℝ₊₊`. -/
def Axiom3StarWith (T : TypeDist) (𝓕 : Set (Measure ℝ)) (κ : ℝ → ℝ) : Prop :=
  ContinuousOn κ (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, 0 < κ u) ∧
    (∀ h : ℝ → ℝ, MonotoneOn h (Icc 0 1) → ∫ u in (0 : ℝ)..1, κ u * h u < 0 →
      ∃ ε : ℕ → ℝ, ∃ Fs : ℕ → Measure ℝ,
        (∀ n, 0 < ε n) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, Fs n ∈ 𝓕) ∧
        Tendsto (fun n => ∫ u in (0 : ℝ)..1, |(quantile (Fs n) u - equityQ 𝓕) / ε n - h u|)
          atTop (𝓝 0)) ∧
    T.Ginv 0 / κ 0 < T.Ginv 1 / κ 1

/-- Axiom 3* (Generalized Smoothness, p. 25): some continuous `κ : [0,1] → ℝ₊₊` satisfies
conditions (i) and (ii). -/
def Axiom3Star (T : TypeDist) (𝓕 : Set (Measure ℝ)) : Prop :=
  ∃ κ : ℝ → ℝ, Axiom3StarWith T 𝓕 κ

end ParetoTiers


