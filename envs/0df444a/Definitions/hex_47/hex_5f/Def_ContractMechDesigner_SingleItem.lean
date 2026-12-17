-- Prove2me | Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
-- name    : ContractMechDesigner_SingleItem
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:35.8284+00:00
-- url     : https://prove2.me/theorems/475f0544-4e5d-54c0-b4d0-21ad73f6330d
-- title:
--   §2.3, Assumption 2.3, Definition C.3 — virtual value, hazard rate, regularity, MHR, monopoly reserve, $F^n$, truncated equal revenue
-- statement:
--   For a law $F$ on $\mathbb R$ (a measure `μ`, CDF $F(z)=\mu(-\infty,z]$): the density $F'$ is the right derivative of the CDF; the hazard rate is $h=F'/(1-F)$ and the virtual value $\phi(z)=z-\frac{1-F(z)}{F'(z)}$. `vvDomain μ` is the set of support points where $\phi$ is a real number ($F'>0$, or $F=1$ at the top of the support, where $\phi(z)=z$).
--
--   $F$ is **regular** if $\phi$ is non-decreasing on its support (with $\phi=-\infty$ where the density vanishes below the top, which can only happen at the bottom of the support) and **MHR** if $h$ is non-decreasing on the support where $F<1$.
--
--   The posted price $p$ earns $p\cdot\Pr[v\ge p]$; the monopoly revenue $R^*$ is its supremum over $\mathrm{supp}(F)$, a monopoly price attains it, and the monopoly reserve $\theta$ is the largest monopoly price (footnote 12). `maxLaw μ n` is the law of the maximum of $n$ i.i.d. draws (CDF $F^n$), giving $\phi^{(n)}$ and $\theta^{(n)}$.
--
--   **Assumption 2.3** for $F$: regular; support a single interval; no atom except at the right endpoint of the support; the CDF left- and right-differentiable in the interior of the support with right derivative $F'$; $F'$ right-continuous; $F(0)<1$.
--
--   **Definition C.3**: the truncated equal-revenue law with revenue $R$ and top $\bar w$ has CDF $0$ on $(-\infty,R]$, $1-R/z$ on $(R,\bar w)$, $1$ on $[\bar w,\infty)$ (the law of $\min(R/U,\bar w)$, $U$ uniform on $(0,1]$).
--
--   **Formalization Note.** Revenue uses $\Pr[v\ge p]$ (the buyer accepts at $v\ge p$); the page's $p(1-F(p))$ differs only at the right-endpoint atom allowed by Assumption 2.3, where its maximum would not be attained. Lean's $x/0=0$ values of $\phi$ and $h$ outside `vvDomain` / where $F=1$ are never used by the statements.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, §2.3, p. 13 (PDF 14); Assumption 2.3, p. 14 (PDF 15); Definition C.3, p. 38 (PDF 39)

import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-!
# Single-item primitives (§2.3 and Assumption 2.3)

Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
§2.3, p. 13 (PDF 14) and Assumption 2.3, p. 14 (PDF 15); Definition C.3, p. 38 (PDF 39);
the order statistic `F^n` of §2.4, p. 14 (PDF 15).

A distribution is a measure `μ` on `ℝ` (a probability measure wherever it matters); its CDF is
Mathlib's `ProbabilityTheory.cdf μ` (right-continuous, `F(z) = μ (-∞, z]`).

**Formalization Note.**
* `density μ z` is the right derivative of the CDF at `z` (`derivWithin F (Ici z) z`, `0` where it
  does not exist). Assumption 2.3 makes the CDF right-differentiable in the interior of the support
  with a right-continuous density, so this is the paper's `F'`. At the right endpoint of the support,
  where the CDF is `1` to the right, `density = 0`.
* `virtualValue μ z = z − (1 − F z)/density μ z` and `hazardRate μ z = density/(1 − F z)` are the
  paper's `ϕ` and `h`. The paper types them `supp(F) → ℝ`; they are real numbers only where the
  density is positive or `F z = 1` (at the top of the support `ϕ(z) = z`, the slope of the revenue
  curve on the quantiles of a top atom). `vvDomain μ` is that set. At a point of the support with
  zero density and `F z < 1` the paper's `ϕ` is `−∞`; under regularity this can only be the left
  endpoint (see `IsRegular`), which carries no mass. Lean's `x / 0 = 0` value there is never used:
  every statement that evaluates `ϕ` restricts to `vvDomain`.
* `survival μ p = μ [p, ∞)` is `Pr[v ≥ p]`; it equals `1 − F(p)` except at an atom.
  `postedRevenue μ p = p · Pr[v ≥ p]` is the expected revenue of the take-it-or-leave-it price `p`
  (the buyer accepts when `v ≥ p`). The paper prints `p·(1 − F(p))`, which differs only at the
  right-endpoint atom that Assumption 2.3 allows, where it would make the maximum unattained.
* `monopolyRevenue μ` is the supremum of `postedRevenue μ` over `supp μ`; `IsRevenueMaximizer μ θ`
  says `θ ∈ supp μ` attains it; `monopolyReserve μ` is the largest such price (footnote 12).
* `maxLaw μ n` is the law of `max_i v_i` for `n` i.i.d. draws from `μ`; its CDF is `F^n`, so
  `virtualValue (maxLaw μ n)` and `monopolyReserve (maxLaw μ n)` are the paper's `ϕ^{(n)}`, `θ^{(n)}`.
-/

noncomputable section

/-- The density `F'` of the paper: the right derivative of the CDF (§2.3, p. 13; Assumption 2.3). -/
def density (μ : Measure ℝ) (z : ℝ) : ℝ := derivWithin (cdf μ) (Ici z) z

/-- The hazard rate `h(p) = F'(p)/(1 − F(p))` (§2.3, p. 13). -/
def hazardRate (μ : Measure ℝ) (z : ℝ) : ℝ := density μ z / (1 - cdf μ z)

/-- The virtual value `ϕ(p) = p − (1 − F(p))/F'(p)` (§2.3, p. 13). -/
def virtualValue (μ : Measure ℝ) (z : ℝ) : ℝ := z - (1 - cdf μ z) / density μ z

/-- The points of the support where the virtual value is a real number: positive density, or the
top of the support (`F z = 1`). -/
def vvDomain (μ : Measure ℝ) : Set ℝ := {z | z ∈ μ.support ∧ (cdf μ z = 1 ∨ 0 < density μ z)}

/-- Regularity (§2.3, p. 13): the virtual value is monotone non-decreasing on the support, read
with `ϕ = −∞` where the density vanishes below the top: `ϕ` is monotone on `vvDomain μ`, and a
support point outside `vvDomain μ` (where `ϕ = −∞`) lies below every support point. -/
def IsRegular (μ : Measure ℝ) : Prop :=
  MonotoneOn (virtualValue μ) (vvDomain μ) ∧
    ∀ z ∈ μ.support, z ∉ vvDomain μ → ∀ y ∈ μ.support, z ≤ y

/-- Monotone hazard rate (§2.3, p. 13): `h` is non-decreasing on the support. Above the last point
with `F < 1` the paper's `h` is `+∞`; Lean's `x / 0 = 0` there is excluded from the domain. -/
def IsMHR (μ : Measure ℝ) : Prop :=
  MonotoneOn (hazardRate μ) {z | z ∈ μ.support ∧ cdf μ z < 1}

/-- `Pr_{v∼μ}[v ≥ p]`. -/
def survival (μ : Measure ℝ) (p : ℝ) : ℝ := (μ (Ici p)).toReal

/-- Expected revenue of the posted price `p`: `p · Pr[v ≥ p]` (§2.3, p. 13). -/
def postedRevenue (μ : Measure ℝ) (p : ℝ) : ℝ := p * survival μ p

/-- The monopoly revenue `R* = max_{p ∈ supp F} p·Pr[v ≥ p]` (§2.3, p. 13). -/
def monopolyRevenue (μ : Measure ℝ) : ℝ := sSup (postedRevenue μ '' μ.support)

/-- `θ` is a monopoly price: a point of the support attaining the monopoly revenue. -/
def IsRevenueMaximizer (μ : Measure ℝ) (θ : ℝ) : Prop :=
  θ ∈ μ.support ∧ ∀ p ∈ μ.support, postedRevenue μ p ≤ postedRevenue μ θ

/-- The monopoly reserve price `θ` (§2.3, p. 13, footnote 12): the largest monopoly price. -/
def monopolyReserve (μ : Measure ℝ) : ℝ := sSup {θ | IsRevenueMaximizer μ θ}

/-- Assumption 2.3 (p. 14, PDF 15) for one contribution distribution `μ` (a probability law,
supplied separately as an instance where it is needed). -/
structure Assumption23 (μ : Measure ℝ) : Prop where
  /-- Regularity: `ϕ` weakly increasing on the support. -/
  regular : IsRegular μ
  /-- Continuity (i): the support is a single interval. -/
  support_ordConnected : μ.support.OrdConnected
  /-- Continuity (ii): the only possible atom is the right endpoint of the support. -/
  atom_right : ∀ z, μ {z} ≠ 0 → ∀ y ∈ μ.support, y ≤ z
  /-- Differentiability: the CDF is left- and right-differentiable in the interior of the support,
  its right derivative being `density μ`. -/
  differentiable : ∀ z ∈ interior μ.support,
    (∃ d, HasDerivWithinAt (cdf μ) d (Iic z) z) ∧
      HasDerivWithinAt (cdf μ) (density μ z) (Ici z) z
  /-- The density `F'` is right-continuous everywhere. -/
  density_rightContinuous : ∀ z, ContinuousWithinAt (density μ) (Ici z) z
  /-- Non-degeneracy: `F(0) < 1`. -/
  nondegenerate : cdf μ 0 < 1

/-- The law of the first-order statistic `max_{i ∈ [n]} v_i` of `n` i.i.d. draws from `μ`
(§2.4, p. 14); its CDF is `F^n`. -/
def maxLaw (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => μ).map fun v => ⨆ i, v i

/-- The truncated equal-revenue distribution of Definition C.3 (p. 38, PDF 39) with monopoly
revenue `R` and top `wbar`: CDF `0` on `(−∞, R]`, `1 − R/z` on `(R, wbar)`, `1` on `[wbar, ∞)`.
It is the law of `min (R/U) wbar` for `U` uniform on `(0, 1]` (an atom `R/wbar` at `wbar`). -/
def truncEqualRevenue (R wbar : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map fun u => min (R / u) wbar

instance (R wbar : ℝ) : IsProbabilityMeasure (truncEqualRevenue R wbar) := by
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioc]⟩
  exact Measure.isProbabilityMeasure_map (by fun_prop)

end

end ContractMechDesigner


