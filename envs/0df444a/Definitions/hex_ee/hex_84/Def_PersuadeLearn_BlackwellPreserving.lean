-- Prove2me | Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving
-- name    : PersuadeLearn_BlackwellPreserving
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:50.9707+00:00
-- url     : https://prove2.me/theorems/ee843c12-7850-5c68-97a8-0bee5db06a96
-- title:
--   Definition 1 — Blackwell order preserving kernels and martingales
-- statement:
--   A kernel $\sigma$ is *Blackwell order preserving* if $\sigma\circ\mu\preceq_B\sigma\circ\nu$ for all probability measures $\mu\preceq_B\nu$ on $[0,1]$. A Markovian martingale ($X_1\sim\mu_1$, kernels $\sigma_t$) is Blackwell order preserving if for every $t=1,\dots,T-1$ some version of $\sigma_t$ — a probability kernel on $[0,1]$ equal to $\sigma_t$ almost everywhere with respect to the law of $X_t$ — is Blackwell order preserving (footnote 6).
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Definition 1 and footnote 6, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_38.hex_5e.Def_PersuadeLearn_Blackwell
import Definitions.hex_64.hex_23.Def_PersuadeLearn_Model

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Definition 1, kernel part (arXiv:2407.13964v1, Definition 1, p. 10 (PDF 10)): a kernel `σ`
is Blackwell order preserving if for all probability measures `μ, ν` on `[0, 1]` with
`μ̄ = ν̄` and `μ ⪯_B ν` one has `σ ∘ μ ⪯_B σ ∘ ν`.

**Formalization Note.** `μ ⪯_B ν` (`BlackwellLE`) already forces `μ̄ = ν̄`, so the equal-mean
clause is not repeated. -/
def IsBlackwellPreserving (σ : Kernel Belief Belief) : Prop :=
  ∀ μ ν : Measure Belief, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    BlackwellLE μ ν → BlackwellLE (μ.bind σ) (ν.bind σ)

/-- Definition 1, martingale part, with footnote 6 (arXiv:2407.13964v1, p. 10 (PDF 10)): the
Markovian martingale with `X_1 ∼ μ₁` and kernels `σ_t` is Blackwell order preserving if for
every `t = 1, …, T − 1` some version of `σ_t` is Blackwell order preserving. A version is a
probability kernel on all of `[0, 1]` that agrees with `σ_t` almost everywhere with respect to
the law of `X_t` (the conditional law of `X_{t+1}` given `X_t` is only determined
`law(X_t)`-a.e., p. 9). -/
def IsBlackwellPreservingMartingale (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    (T : ℕ∞) : Prop :=
  ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T →
    ∃ σ' : Kernel Belief Belief, IsProbKernel σ' ∧ IsBlackwellPreserving σ' ∧
      ∀ᵐ x ∂(lawX μ₁ σ t), σ' x = σ t x

end PersuadeLearn


