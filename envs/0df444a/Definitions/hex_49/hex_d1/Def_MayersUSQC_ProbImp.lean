-- Prove2me | Definitions.hex_49.hex_d1.Def_MayersUSQC_ProbImp
-- name    : MayersUSQC_ProbImp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:15.131482+00:00
-- url     : https://prove2.me/theorems/49d1cec9-9379-5834-8b70-56d4f14aba29
-- title:
--   Probabilistic implication $A\Rightarrow_\gamma B$ and its conditional form (Definition 2)
-- statement:
--   For events $A,B,C$ of a probability space, $A\Rightarrow_\gamma B$ ("$A$ probabilistically implies $B$ except with probability $\gamma$") means $\Pr(A\wedge\bar B)\le\gamma$, and $A\Rightarrow_{\gamma|C}B$ means $\Pr(A\wedge\bar B\mid C)\le\gamma$.
--
--   **Formalization Note** Events are sets of a measure space with a probability measure $\mu$; $\Pr$ is `μ.real`. The conditional probability is Mathlib's `ProbabilityTheory.cond μ C`, $\Pr(X\mid C)=\Pr(X\cap C)/\Pr(C)$ for measurable $C$ with $\Pr(C)>0$; when $\Pr(C)=0$ the conditioned measure is $0$, so $A\Rightarrow_{\gamma|C}B$ then reads $0\le\gamma$ (the paper leaves this case undefined).
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Definition 2, p. 356

import Mathlib

/-!
# Probabilistic implication (Definition 2)

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Definition 2, p. 356.

Events are sets of outcomes of a probability space `(Ω, μ)`. The paper's probability space is the
finite set of outcomes of the protocol, where every set is an event; a general measure space
specializes to it.
-/

namespace MayersUSQC

open MeasureTheory ProbabilityTheory

/-- Definition 2 (p. 356): the event `A` probabilistically implies the event `B` except with
probability `γ`, written `A ⇒_γ B`, if `Pr(A ∧ B̄) ≤ γ`. -/
def ProbImp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (γ : ℝ) (A B : Set Ω) : Prop :=
  μ.real (A ∩ Bᶜ) ≤ γ

/-- Definition 2 (p. 356): `A ⇒_{γ|C} B` if `Pr(A ∧ B̄ | C) ≤ γ`. The conditional probability is
Mathlib's `ProbabilityTheory.cond μ C` (`μ[|C]`), `Pr(X | C) = Pr(X ∩ C) / Pr(C)` for a measurable
`C` with `Pr(C) > 0`; when `Pr(C) = 0` the conditioned measure is `0`, so the condition reads
`0 ≤ γ`. -/
def CondProbImp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (γ : ℝ) (C A B : Set Ω) : Prop :=
  (ProbabilityTheory.cond μ C).real (A ∩ Bᶜ) ≤ γ

end MayersUSQC


