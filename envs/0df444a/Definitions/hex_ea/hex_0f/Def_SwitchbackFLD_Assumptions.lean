-- Prove2me | Definitions.hex_ea.hex_0f.Def_SwitchbackFLD_Assumptions
-- name    : SwitchbackFLD_Assumptions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:57:36.522486+00:00
-- url     : https://prove2.me/theorems/ea0f06ad-350e-5529-8b4b-402dc0c126cf
-- title:
--   Assumptions 1–4 (bounded patience, limit demand, approximable demand, conditional-demand regularity) and weighted cohorts
-- statement:
--   1. **Assumption 1 (p. 10):** $\Gamma<1$ and $\gamma(\omega)<\Gamma$ for every buyer.
--   2. **Assumption 2 (p. 11):** the Cesàro limit $D(p)$ of (6) exists at every $p$, and $D$ is twice differentiable.
--   3. **Assumption 3 (p. 12):** $|d(p^*)|<d_0$, and $|d'(p)|<\rho$ for $|p-p^*|<\epsilon_0$.
--   4. **Assumption 4 (p. 12):** the constants satisfy $H,d_0,\rho,\epsilon_0>0$. There are:
--      - a probability measure $\nu$ on $[0,\Gamma]$;
--      - measurable densities $\mu_t=dG_t/d\nu$ of the patience laws, $G_t(A)=\mu\{t(\omega)=t,\gamma(\omega)\in A\}=\int_A\mu_t\,d\nu$;
--      - measurable versions $D_{t|\gamma}(p)\in[0,1]$ of the conditional demand, with $\mu\{t(\omega)=t,\gamma(\omega)\in A,v(\omega)\ge p\}=\int_AD_{t|\gamma}(p)\mu_t(\gamma)\,\nu(d\gamma)$;
--      - a set $E\subseteq[0,\Gamma]$ with $\nu(E)=1$.
--
--      For $\gamma\in E$ and every $t$:
--      - $0\le\mu_t(\gamma)\le H$;
--      - $D_{t|\gamma}$ is twice differentiable on $I=(p^*-\epsilon_0,p^*+\epsilon_0)$, with $|d_{t|\gamma}(p^*)|\le d_0$ and $|d'_{t|\gamma}|\le\rho$ on $I$;
--      - the weighted averages $D_\gamma(p)=\lim\frac1T\sum_tD_{t|\gamma}(p)\mu_t(\gamma)$ (8) exist at every $p$, $D_\gamma$ is twice differentiable, and $D'_\gamma(p)=\lim\frac1T\sum_td_{t|\gamma}(p)\mu_t(\gamma)$ on $I$ (9).
--   5. **Weighted cohort (Lemma 4, p. 41):** a population in which every buyer has the same patience $\gamma\in[0,\Gamma)$, $\Gamma<1$, with arrival masses $\mu_t\le H$ in place of $1$. The weighted demand $A_t(p)=\mu\{t(\omega)=t,v(\omega)\ge p\}$ is twice differentiable on $I$ with $|A_t'(p^*)|\le Hd_0$ and $|A_t''|\le H\rho$ there. Its Cesàro limits exist at every price and form a twice differentiable $D_\gamma$, and the averaged derivatives converge to $D_\gamma'$ on $I$.
--
--   **Formalization Note** Assumptions 3 and 4 share the constants $d_0,\rho,\epsilon_0$. Assumption 3's bounds are strict and Assumption 4's are not, as printed. Weighted conditional quantities vanish where $\mu_t(\gamma)=0$ because they are products with $\mu_t$.
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Assumptions 1–4, pp. 10–12; Lemma 4 and the proof of Theorem 4, pp. 40–41

import Mathlib
import Definitions.hex_c2.hex_d5.Def_SwitchbackFLD_Population

namespace SwitchbackFLD

/-!
# Assumptions 1–4 and weighted cohorts

Wu, Johari, Syrgkanis and Weintraub, *Switchback Price Experiments with Forward-Looking Demand*,
arXiv:2410.14904v2, Assumption 1 (p. 10), Assumption 2 (p. 11), Assumption 3 (p. 12),
Assumption 4 with the conditional demands, the patience laws `G_t ≪ ν` and their densities
`µ_t` (p. 12), and the weighted cohorts of Lemma 4 (p. 41, proof of Theorem 4 p. 40).

**Formalization Note.**
* "Twice differentiable" is `Differentiable ℝ f ∧ Differentiable ℝ (deriv f)`; on the open
  interval `I = (p* − ϵ0, p* + ϵ0)` it is `DifferentiableOn` of `f` and of `deriv f`, and
  `deriv` agrees with the derivative within `I` there.
* Assumption 3 bounds are strict (`|d(p*)| < d0`, `|d′(p)| < ρ` for `|p − p*| < ϵ0`); Assumption
  4 bounds are non-strict, as printed. The two assumptions share the symbols `d0, ρ, ϵ0`, which
  are one set of class constants.
* Assumption 4: `ν` is a probability measure carried by `[0, Γ]`; `dens t` is a measurable
  version of `µ_t = dG_t/dν`, i.e. `G_t(A) = μ{t(ω) = t, γ(ω) ∈ A} = ∫_A µ_t dν` for measurable
  `A`; `Dc t γ p` is a measurable version (with values in `[0,1]`) of the conditional demand
  `D_{t|γ}(p) = 1 − F_{t|γ}(p−)`, i.e. `μ{t(ω) = t, γ(ω) ∈ A, v(ω) ≥ p} = ∫_A D_{t|γ}(p) µ_t dν`.
  The paper chooses such measurable versions (p. 12); they are existentially quantified.
  Weighted conditional quantities `D_{t|γ} µ_t` vanish where `µ_t(γ) = 0` automatically because
  they are products with `dens`. `E ⊆ [0, Γ]` has `ν(E) = 1`, written `ν Eᶜ = 0`.
* `D_γ(p) = lim (1/T) Σ_t D_{t|γ}(p) µ_t(γ)` (8) is taken as `limUnder`, a genuine limit since
  its existence is part of the assumption; (9) is the derivative-limit condition on `I`.
* `IsWeightedCohort` is the object of Lemma 4's second sentence: a population of a single
  patience level `γ` whose period-`t` arrival mass `µ_t ≤ H` replaces the unit mass, whose
  weighted demand `A_t(p) = μ{t(ω) = t, v(ω) ≥ p}` (`= µ_t D_{t|γ}(p)`) obeys the bounds used in
  the proof of Theorem 4 (p. 40: `|A_t′(p*)| ≤ H d0`, `|A_t″| ≤ Hρ` on `I`), and whose
  time-average and derivative limits (8)–(9) exist.
-/

open MeasureTheory ProbabilityTheory Filter Topology

/-- Assumption 1 (Bounded patience, p. 10): `Γ < 1` and `γ(ω) < Γ` for every buyer. -/
def Assumption1 (Γ : ℝ) (P : Population) : Prop :=
  Γ < 1 ∧ ∀ ω, P.pat ω < Γ

/-- Assumption 2 (p. 11): the Cesàro limit (6) of the static demands exists at every price, and
the limit `D` is twice differentiable. -/
def Assumption2 (P : Population) : Prop :=
  (∀ p : ℝ, ∃ L, Tendsto (cesaro fun t => staticDemand P t p) atTop (𝓝 L)) ∧
    Differentiable ℝ (avgDemand P) ∧ Differentiable ℝ (deriv (avgDemand P))

/-- Assumption 3 (Uniformly approximable demand, p. 12), with constants `ϵ0, d0, ρ`:
`|d(p*)| < d0` and `|d′(p)| < ρ` for every `p` in the `ϵ0`-neighbourhood of `p*`. -/
def Assumption3 (pstar ϵ0 d0 ρ : ℝ) (P : Population) : Prop :=
  |deriv (avgDemand P) pstar| < d0 ∧
    ∀ p, |p - pstar| < ϵ0 → |deriv (deriv (avgDemand P)) p| < ρ

/-- Assumption 4 (Regularity of conditional demand, p. 12), with constants `Γ, H, d0, ρ, ϵ0`. -/
def Assumption4 (pstar Γ H d0 ρ ϵ0 : ℝ) (P : Population) : Prop :=
  0 < H ∧ 0 < d0 ∧ 0 < ρ ∧ 0 < ϵ0 ∧
  ∃ (ν : Measure ℝ) (dens : ℕ → ℝ → ℝ) (Dc : ℕ → ℝ → ℝ → ℝ) (E : Set ℝ),
    IsProbabilityMeasure ν ∧ ν (Set.Icc 0 Γ)ᶜ = 0 ∧ E ⊆ Set.Icc 0 Γ ∧ ν Eᶜ = 0 ∧
    -- `G_t ≪ ν` with density `µ_t = dens t`
    (∀ t : ℕ, 1 ≤ t → Measurable (dens t) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (P.μ {ω | P.arr ω = t ∧ P.pat ω ∈ A}).toReal = ∫ γ in A, dens t γ ∂ν) ∧
    -- `Dc t γ p` is a version of the conditional demand `D_{t|γ}(p)`
    (∀ t : ℕ, 1 ≤ t → ∀ p : ℝ, Measurable (fun γ => Dc t γ p) ∧
      (∀ γ, 0 ≤ Dc t γ p ∧ Dc t γ p ≤ 1) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (P.μ {ω | P.arr ω = t ∧ P.pat ω ∈ A ∧ p ≤ P.val ω}).toReal =
          ∫ γ in A, Dc t γ p * dens t γ ∂ν) ∧
    -- density bound and local regularity of `D_{t|γ}` on `I = (p* − ϵ0, p* + ϵ0)`
    (∀ γ ∈ E, ∀ t : ℕ, 1 ≤ t →
      0 ≤ dens t γ ∧ dens t γ ≤ H ∧
      DifferentiableOn ℝ (Dc t γ) (Set.Ioo (pstar - ϵ0) (pstar + ϵ0)) ∧
      DifferentiableOn ℝ (deriv (Dc t γ)) (Set.Ioo (pstar - ϵ0) (pstar + ϵ0)) ∧
      |deriv (Dc t γ) pstar| ≤ d0 ∧
      ∀ p ∈ Set.Ioo (pstar - ϵ0) (pstar + ϵ0), |deriv (deriv (Dc t γ)) p| ≤ ρ) ∧
    -- the weighted time averages (8) and (9)
    (∀ γ ∈ E,
      (∀ p : ℝ, ∃ L, Tendsto (cesaro fun t => Dc t γ p * dens t γ) atTop (𝓝 L)) ∧
      Differentiable ℝ (fun p => limUnder atTop (cesaro fun t => Dc t γ p * dens t γ)) ∧
      Differentiable ℝ
        (deriv fun p => limUnder atTop (cesaro fun t => Dc t γ p * dens t γ)) ∧
      ∀ p ∈ Set.Ioo (pstar - ϵ0) (pstar + ϵ0),
        Tendsto (cesaro fun t => deriv (Dc t γ) p * dens t γ) atTop
          (𝓝 (deriv (fun p => limUnder atTop (cesaro fun t => Dc t γ p * dens t γ)) p)))

/-- A weighted cohort (Lemma 4, p. 41): measurable arrival times, values and beliefs; every buyer
has patience `γ ∈ [0, Γ)`, `Γ < 1`; values in `[0,V]`; arrivals in `{1,2,…}` with period masses
`µ_t ≤ H` (instead of `1`); the weighted demand `A_t = staticDemand P t` is twice
differentiable on `I` with `|A_t′(p*)| ≤ H d0` and `|A_t″| ≤ Hρ` there; its time averages
converge at every price to a twice differentiable `D_γ`, and the averaged derivatives converge to
`D_γ′` on `I`. -/
def IsWeightedCohort (V Γ H d0 ρ ϵ0 pstar γ : ℝ) (P : Population) : Prop :=
  Measurable P.arr ∧ Measurable P.val ∧ BeliefMeasurable P ∧ (∀ ω, 1 ≤ P.arr ω) ∧
  (∀ ω, 0 ≤ P.val ω ∧ P.val ω ≤ V) ∧ (∀ ω, P.pat ω = γ) ∧ 0 ≤ γ ∧ γ < Γ ∧ Γ < 1 ∧
  0 < H ∧ 0 < d0 ∧ 0 < ρ ∧ 0 < ϵ0 ∧
  (∀ t : ℕ, 1 ≤ t → P.μ {ω | P.arr ω = t} ≤ ENNReal.ofReal H) ∧
  (∀ t : ℕ, 1 ≤ t →
    DifferentiableOn ℝ (staticDemand P t) (Set.Ioo (pstar - ϵ0) (pstar + ϵ0)) ∧
    DifferentiableOn ℝ (deriv (staticDemand P t)) (Set.Ioo (pstar - ϵ0) (pstar + ϵ0)) ∧
    |deriv (staticDemand P t) pstar| ≤ H * d0 ∧
    ∀ p ∈ Set.Ioo (pstar - ϵ0) (pstar + ϵ0), |deriv (deriv (staticDemand P t)) p| ≤ H * ρ) ∧
  (∀ p : ℝ, ∃ L, Tendsto (cesaro fun t => staticDemand P t p) atTop (𝓝 L)) ∧
  Differentiable ℝ (avgDemand P) ∧ Differentiable ℝ (deriv (avgDemand P)) ∧
  ∀ p ∈ Set.Ioo (pstar - ϵ0) (pstar + ϵ0),
    Tendsto (cesaro fun t => deriv (staticDemand P t) p) atTop (𝓝 (deriv (avgDemand P) p))

end SwitchbackFLD


