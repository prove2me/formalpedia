-- Prove2me | Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
-- name    : PersuadeLearn_Interval
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:39.181746+00:00
-- url     : https://prove2.me/theorems/13606f55-170d-5007-a894-8fbc3b0f0748
-- title:
--   Definition 3 — interval stopping rules, interval measures and interval policies
-- statement:
--   An interval stopping rule has intervals $[\underline y_t,\bar y_t]$ with $\tau_t=1$ if $x_t\in(\underline y_t,\bar y_t)$, $\tau_t=0$ if $x_t\notin[\underline y_t,\bar y_t]$ (endpoint probabilities free) and $E[X_t\mid\tau=t]=l$, read as $E[X_t;\tau=t]=l\,P(\tau=t)$. In measure form, $\nu\le\mu$ is an interval measure if $\nu=\mu$ on an open interval, $\nu=0$ off its closure, and $\int x\,d\nu=l|\nu|$ (the zero measure included); an interval policy uses an interval measure in every period.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Definition 3, p. 13 (PDF 13); Appendix C, p. 38

import Mathlib
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- An interval measure of `μ` (arXiv:2407.13964v1, Definition 3 and the paragraph after it,
p. 13 (PDF 13)): `ν ≤ μ` with `ν = μ` on an open interval `(a, b)`, `ν = 0` off `[a, b]`
(the endpoints may be charged partially), and `ν̄ = l`.

**Formalization Note.** `ν̄ = l` is read multiplicatively, `∫ x dν = l |ν|`, so the zero measure
is an interval measure (Appendix C, p. 38: "either `ν_t` is the zero measure or `ν̄_t = l`"). -/
def IsIntervalMeasure (l : ℝ) (μ ν : Measure Belief) : Prop :=
  ν ≤ μ ∧ firstMoment ν = l * mass ν ∧
    ∃ a b : ℝ,
      ν.restrict {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} =
        μ.restrict {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} ∧
      ν {x : Belief | (x : ℝ) < a ∨ b < (x : ℝ)} = 0

/-- An interval stopping rule (arXiv:2407.13964v1, Definition 3, p. 13 (PDF 13)): there are
intervals `[a_t, b_t]` (the paper's `[y̲_t, ȳ_t]`) such that for every `t = 1, …, T`
(i) `τ_t(x_1, …, x_t) = 1` if `x_t ∈ (a_t, b_t)`, (ii) `τ_t(x_1, …, x_t) = 0` if
`x_t ∉ [a_t, b_t]`, and (iii) `E[X_t | τ = t] = l`.

**Formalization Note.** (iii) is read multiplicatively, `E[X_t ; τ = t] = l P(τ = t)`, so a
period with `P(τ = t) = 0` is allowed. The stopping probabilities at the endpoints are left free,
as in the paper. -/
def IsIntervalRule (l : ℝ) (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (τ : ℕ → (ℕ → Belief) → ℝ) : Prop :=
  IsStoppingRule T τ ∧
    ∃ a b : ℕ → ℝ, ∀ t, InHorizon T t →
      (∀ ω, a t < (X t ω : ℝ) → (X t ω : ℝ) < b t → τ t ω = 1) ∧
      (∀ ω, (X t ω : ℝ) < a t ∨ b t < (X t ω : ℝ) → τ t ω = 0) ∧
      firstMoment (stopLaw μ₁ σ τ t) = l * mass (stopLaw μ₁ σ τ t)

/-- An interval policy in the mass-elimination formulation (arXiv:2407.13964v1, p. 13 and
Appendix C, p. 37 (PDF 13, 37)): the eliminated measure is an interval measure of the remaining
mass in every period `t = 1, …, T`. -/
def IsIntervalSeq (l : ℝ) (T : ℕ∞) (μ ν : ℕ → Measure Belief) : Prop :=
  ∀ t, InHorizon T t → IsIntervalMeasure l (μ t) (ν t)

end PersuadeLearn


