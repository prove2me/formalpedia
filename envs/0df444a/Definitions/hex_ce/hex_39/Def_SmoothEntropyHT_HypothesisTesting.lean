-- Prove2me | Definitions.hex_ce.hex_39.Def_SmoothEntropyHT_HypothesisTesting
-- name    : SmoothEntropyHT_HypothesisTesting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:53.001905+00:00
-- url     : https://prove2.me/theorems/ce391e4d-ab01-56dc-858c-c3035047a41a
-- title:
--   Tests, type I/II errors, the optimal type II error $\beta_\varepsilon$ and the strong converse rate $R_{sc}$ (Definition 12)
-- statement:
--   Binary hypothesis testing of $H_0:\rho$ against $H_1:\sigma$ (Sec. III).
--
--   * A **test** is an operator $0\le\Pi\le I$ (the POVM $\{\Pi,I-\Pi\}$); its type I error is $\alpha(\Pi)=\operatorname{Tr}[(I-\Pi)\rho]$ (12) and its type II error $\beta(\Pi)=\operatorname{Tr}[\Pi\sigma]$ (13).
--   * The **optimal type II error** is $\beta_\varepsilon(\rho\|\sigma)=\min\{\beta(\Pi):\alpha(\Pi)\le\varepsilon\}$ (p. 7).
--   * **Definition 12.** A real $R$ is an admissible strong converse rate if every sequence of tests $\Pi_n$ on $H^{\otimes n}$ with $\limsup_n\frac1n\log\operatorname{Tr}\Pi_n\sigma^{\otimes n}\le-R$ has $\operatorname{Tr}(I_n-\Pi_n)\rho^{\otimes n}\to1$; the **asymptotic strong converse rate** $R_{sc}$ is the infimum of the admissible $R$.
--
--   **Formalization Note** $\beta_\varepsilon$ is the real infimum of the attained values; for $\varepsilon\ge0$ the set is nonempty ($\Pi=I$) and bounded below by $0$, and the paper's minimum is attained, so it is the same number. Definition 12 says "the smallest number $R$ such that if [the rate condition holds] for some sequence of tests then [the type I error tends to 1]". The set of admissible $R$ is upward closed and its infimum $D(\rho\|\sigma)$ is in general not admissible (Stein-optimal tests at a fixed type I error have exponent $D$), so "smallest" is read as the infimum, and the implication is read for every test sequence. $R_{sc}$ is in `EReal` with $\inf\emptyset=+\infty$, and $\log0=-\infty$. Sequences of tests are indexed by all $n\in\mathbb N$; the $n=0$ term does not affect the limsup or the limit.
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Sec. III, Eqs. (12)–(13) and Definition 12, pp. 7–8

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder

namespace SmoothEntropyHT

/-!
# Binary quantum hypothesis testing: tests, error probabilities, `β_ε`, `R_sc`

Datta, Mosonyi, Hsieh, Brandão, arXiv:1106.3089v4, Sec. III, Eqs. (12)–(13) and Definition 12,
pp. 7–8. Null hypothesis `H₀ : ρ`, alternative `H₁ : σ`, density operators on `ℂ^d`.
-/

variable {d : Type} [Fintype d] [DecidableEq d]

/-- A test: an operator `0 ≤ Π ≤ I`, i.e. the POVM `{Π, I − Π}` (p. 7). -/
def IsTest (T : Matrix d d ℂ) : Prop :=
  T.PosSemidef ∧ (1 - T).PosSemidef

/-- Eq. (12): the type I error `α(Π) = Tr[(I − Π)ρ]`. -/
noncomputable def typeIErr (ρ T : Matrix d d ℂ) : ℝ :=
  rtr ((1 - T) * ρ)

/-- Eq. (13): the type II error `β(Π) = Tr[Π σ]`. -/
noncomputable def typeIIErr (σ T : Matrix d d ℂ) : ℝ :=
  rtr (T * σ)

/-- p. 7: the optimal type II error `β_ε(ρ‖σ) = min {β(Π) : α(Π) ≤ ε}` over all tests, as the
infimum of the set of attained values (nonempty for `ε ≥ 0` since `Π = I` has `α = 0`, bounded
below by `0`; the minimum is attained by compactness, so the value is the same). -/
noncomputable def betaOpt (ε : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  sInf {b : ℝ | ∃ T : Matrix d d ℂ, IsTest T ∧ typeIErr ρ T ≤ ε ∧ b = typeIIErr σ T}

/-- The admissibility condition of Definition 12 (p. 8) for a real rate `R`: **every** sequence
of tests `Π_n` on `H^{⊗n}` with `limsup_n (1/n) log Tr Π_n σ^{⊗n} ≤ −R` has
`Tr(I_n − Π_n) ρ^{⊗n} → 1` (`log 0 = −∞`, values in `EReal`). -/
def IsStrongConverseRate (ρ σ : Matrix d d ℂ) (R : ℝ) : Prop :=
  ∀ T : ∀ n : ℕ, Matrix (Fin n → d) (Fin n → d) ℂ, (∀ n, IsTest (T n)) →
    limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * elog2 (typeIIErr (tensorPow n σ) (T n)))
        atTop ≤ ((-R : ℝ) : EReal) →
    Tendsto (fun n : ℕ => typeIErr (tensorPow n ρ) (T n)) atTop (𝓝 1)

/-- Definition 12 (p. 8): the asymptotic strong converse rate `R_sc`, the infimum (in `EReal`,
`inf ∅ = +∞`) of the admissible real rates `R`. The admissible set is upward closed, so this is
the paper's "smallest number R" read as an infimum. -/
noncomputable def strongConverseRate (ρ σ : Matrix d d ℂ) : EReal :=
  sInf {x : EReal | ∃ R : ℝ, x = (R : EReal) ∧ IsStrongConverseRate ρ σ R}

end SmoothEntropyHT


