-- Prove2me | Definitions.hex_d4.hex_1c.Def_HiddenCodeSampling_QueryModel
-- name    : HiddenCodeSampling_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:00.431702+00:00
-- url     : https://prove2.me/theorems/d41c78b9-a4d5-58d4-ba42-db9a457fbd1e
-- title:
--   Randomized adaptive classical query algorithms and transcript conditioning
-- statement:
--   A **deterministic adaptive query algorithm** with oracle points $V$, answers $A$ and outputs $O$ is a finite tree: at each node it either stops with an output in $O$, or queries the oracle at a point $v\in V$ and continues with the subtree selected by the answer. Run against an oracle $f:V\to A$ it produces an output and makes a certain number of queries.
--
--   A **randomized** algorithm (a classical prover) consists of a probability vector $(w_\omega)_{\omega\in\Omega}$ on a finite set $\Omega$ of coin outcomes and a deterministic tree for every $\omega$. It **makes at most $q$ queries** if every one of its trees makes at most $q$ queries on every oracle. Its success probability against $f$ for a predicate on outputs is $\sum_\omega w_\omega\,\mathbf 1[\text{the output of tree }\omega\text{ on }f\text{ satisfies the predicate}]$.
--
--   For a uniformly random oracle $f:V\to A$, a finite set $Q\subseteq V$ and answers $a$, the **conditional expectation given the transcript** is the uniform average of $g(f)$ over the oracles that agree with $a$ on $Q$. This is conditioning on a transcript that queried exactly the points of $Q$ and received the answers $a|_Q$: the unqueried values remain independent and uniform (Appendix D.2).
--
--   These objects model classical Bob in Section 6 and the conditioning in Lemma D.2 and Corollary D.3.
--
--   **Formalization Note** Restricting to a finite coin space loses no generality: with finitely many oracle points, answers and outputs, a run of at most $q$ queries is determined by one of finitely many trees, so every randomized algorithm induces a distribution on finitely many trees. No time or computability restriction is imposed, as in the paper's information-theoretic bounds. The platform's `TriFormQ.AdaptiveAlg` (a quantum algorithm) and `QNatProofs.OracleAlg` (a Turing-machine model on bit strings with a time bound) are not this object, so a minimal model is defined.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.1, p. 29 (PDF 29); Theorem 6.1, p. 30; Appendix D.2, p. 42

import Mathlib
import Definitions.hex_fc.hex_b1.Def_HiddenCodeSampling_Basic

namespace HiddenCodeSampling

/-!
# Randomized adaptive classical query algorithms (classical Bob)

arXiv:2510.05262v2, Section 6.1, p. 29 (PDF 29): "A classical query returns f(v) for one input v";
Theorem 6.1, p. 30: "any classical prover making at most q adaptive evaluation queries";
Appendix D.2, p. 42: "let T record Bob's random coins and the transcript of at most q classical
queries. Conditioning on T means fixing Bob's queries, the answers he received, and his random
coins. This also fixes his submitted batch".

**Formalization Note.** A deterministic adaptive algorithm is a query tree: at each node it either
stops with an output or queries the oracle at a point and branches on the answer. A randomized
algorithm draws a deterministic tree according to an arbitrary probability vector on a finite set
`Ω` of coin outcomes. This loses no generality: with finitely many oracle points, answers and
outputs, a run of at most `q` queries is determined by one of finitely many trees, so every
randomized algorithm induces a probability distribution on a finite set of trees. The query
budget is a worst-case bound: every run, on every oracle, makes at most `q` queries. No time or
computability restriction is imposed on the algorithm (the bounds are information-theoretic).
-/

/-- A deterministic adaptive query algorithm with oracle points `V`, answers `A` and outputs `O`:
either it has stopped with an output, or it queries the oracle at `v` and continues with the
subtree selected by the answer. -/
inductive QueryTree (V A O : Type) : Type where
  | done (o : O)
  | query (v : V) (next : A → QueryTree V A O)

namespace QueryTree

variable {V A O : Type}

/-- The output of the algorithm when its queries are answered by the oracle `f`. -/
def run : QueryTree V A O → (V → A) → O
  | done o, _ => o
  | query v next, f => (next (f v)).run f

/-- The number of oracle queries the algorithm makes on the oracle `f`. -/
def numQueries : QueryTree V A O → (V → A) → ℕ
  | done _, _ => 0
  | query v next, f => 1 + (next (f v)).numQueries f

end QueryTree

/-- A randomized adaptive query algorithm: a probability vector `weight` on a finite set `Ω` of coin
outcomes, and for each coin outcome a deterministic query tree. -/
structure RandProver (Ω : Type) [Fintype Ω] (V A O : Type) where
  /-- The probability of each coin outcome. -/
  weight : Ω → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω = 1
  /-- The deterministic algorithm run on coin outcome `ω`. -/
  tree : Ω → QueryTree V A O

namespace RandProver

variable {Ω : Type} [Fintype Ω] {V A O : Type}

/-- The algorithm makes at most `q` queries: on every coin outcome and every oracle. -/
def QueryBounded (P : RandProver Ω V A O) (q : ℕ) : Prop :=
  ∀ ω f, (P.tree ω).numQueries f ≤ q

/-- The probability, over the coins, that the output of the algorithm run against the oracle `f`
satisfies `good`. -/
noncomputable def successProb (P : RandProver Ω V A O) (f : V → A) (good : O → Prop) : ℝ :=
  ∑ ω, P.weight ω * ind (good ((P.tree ω).run f))

end RandProver

/-- The conditional expectation of `g(f)` for a uniformly random oracle `f : V → A` given its
values on the finite set `Q` of queried points: the uniform average of `g` over the oracles that
agree with `a` on `Q`. This is conditioning on a transcript that queried exactly the points of `Q`
and received the answers `a|_Q` (Appendix D.2, p. 42). -/
noncomputable def condAvg {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    (Q : Finset V) (a : V → A) (g : (V → A) → ℝ) : ℝ :=
  open Classical in
  (∑ f ∈ (Finset.univ.filter fun f : V → A => ∀ v ∈ Q, f v = a v), g f) /
    ((Finset.univ.filter fun f : V → A => ∀ v ∈ Q, f v = a v).card : ℝ)

end HiddenCodeSampling


