-- Prove2me | Definitions.hex_fa.hex_b5.Def_EqualPay_QueryAlg
-- name    : EqualPay_QueryAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:07.649487+00:00
-- url     : https://prove2.me/theorems/fab5b3c7-dcd1-5621-9d33-938d2a67e038
-- title:
--   Randomized adaptive demand-query algorithms (information-theoretic), demand-answer rules, runs and expected output value
-- statement:
--   A **demand-query algorithm** for instances with $n$ agents and $m$ actions maps the explicit data (owners, costs) and the history of (price vector, answer) pairs to a distribution over its next step: a demand query at a real price vector, or halting with a share vector. A **demand-answer rule** returns a member of the demand set as a function of the price vector and the demand set. The algorithm **asks at most $M$ queries** on an instance if its run of $M+1$ rounds halts with probability one; the **expected value** of its output is the expectation of a value function over the output distribution. A deterministic algorithm has point-mass steps.
--
--   **Formalization Note** No running-time or computability restriction: the lower bounds are information-theoretic (p. 16). Ties among demand bundles are broken by a rule that depends only on the prices and the demand set, which is what the proof of Lemma 4.10 needs; the theorems quantify over every such rule.
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, §4.1, pp. 16 and 20; Appendix B.3, p. 35

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

namespace EqualPay

variable {n m : ℕ}

/-- A step of a demand-query algorithm: a demand query at a real price vector, or halting with a share vector. -/
inductive QStep (n m : ℕ) where
  | ask (p : Fin m → ℝ)
  | out (α : Fin n → ℝ)

/-- A **randomized adaptive demand-query algorithm** for instances with `n` agents and `m` actions
(arXiv:2601.15478v2, Theorem 4.2, p. 16; Lemma 4.10, p. 20; Theorem B.8, p. 35): from the explicit data of the
instance (the owner of every action and the costs) and the history of (price vector, answer) pairs, a
distribution over its next step.

**Formalization Note** The lower bounds are information-theoretic ("Our result is information-theoretic", p. 16):
no running-time or computability restriction, real prices, arbitrary adaptivity and randomness (each step is drawn
from a countably supported distribution). Only demand queries are asked (the proof of Theorem 4.2 simulates value
queries by demand queries, p. 20). -/
structure QueryAlg (n m : ℕ) where
  /-- The distribution of the next step. -/
  next : (Fin m → Fin n) → (Fin m → ℝ) → List ((Fin m → ℝ) × Finset (Fin m)) → PMF (QStep n m)

/-- A **deterministic** query algorithm: every step is a point mass. -/
def QueryAlg.IsDeterministic (A : QueryAlg n m) : Prop :=
  ∀ o c h, ∃ s, A.next o c h = PMF.pure s

/-- A **demand-answer rule**: which bundle the demand oracle returns, as a function of the price vector and of the
demand *set* `D_f(p)`. It is valid if it always returns a member of a non-empty demand set.

**Formalization Note** The proof of Lemma 4.10 (p. 20) transfers runs from `I'` to `I(G)` through Lemma 4.4,
which equates demand sets; so ties among maximizers are broken by a rule that sees only `p` and the demand set.
The theorems quantify over every valid rule. -/
structure DemandRule (m : ℕ) where
  /-- The answer at prices `p` when the demand set is `D`. -/
  pick : (Fin m → ℝ) → Finset (Finset (Fin m)) → Finset (Fin m)

/-- Validity of a demand-answer rule. -/
def DemandRule.IsValid (σ : DemandRule m) : Prop := ∀ p D, D.Nonempty → σ.pick p D ∈ D

/-- **Running a query algorithm** on the instance `I` with demand answers `σ`, for at most `t` further rounds from
the history `h`: the distribution of the output (`none` if it has not halted). -/
noncomputable def queryRun (A : QueryAlg n m) (σ : DemandRule m) (I : Instance n m) :
    ℕ → List ((Fin m → ℝ) × Finset (Fin m)) → PMF (Option (Fin n → ℝ))
  | 0, _ => PMF.pure none
  | t + 1, h => (A.next I.owner I.c h).bind fun s =>
    match s with
    | .out α => PMF.pure (some α)
    | .ask p => queryRun A σ I t (h ++ [(p, σ.pick p (I.demandSet p))])

/-- `A` asks at most `M` demand queries on every run on `I`: within `M + 1` rounds it has halted with
probability one. -/
def QueryAlg.QueriesAtMost (A : QueryAlg n m) (σ : DemandRule m) (I : Instance n m) (M : ℕ) : Prop :=
  queryRun A σ I (M + 1) [] none = 0

/-- The expectation of `V` over the output of a run distribution (`none` counts `0`). -/
noncomputable def expectedOut (μ : PMF (Option (Fin n → ℝ))) (V : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑' o : Option (Fin n → ℝ), (μ o).toReal * (match o with | some α => V α | none => 0)

end EqualPay


