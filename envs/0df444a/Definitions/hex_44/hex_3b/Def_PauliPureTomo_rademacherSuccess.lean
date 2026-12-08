-- Prove2me | Definitions.hex_44.hex_3b.Def_PauliPureTomo_rademacherSuccess
-- name    : PauliPureTomo_rademacherSuccess
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:53.911478+00:00
-- url     : https://prove2.me/theorems/443bdab8-0e54-53ef-b20a-2fba5c35e134
-- title:
--   Nonadaptive query schemes for Theorems 14 and 15
-- statement:
--   Definition 13 (p. 14) and Theorems 14–15. A (possibly randomized) **nonadaptive scheme** is a probability law on pairs (list of queries, seed), drawn before any measurement; the seed $\in\mathbb N$ carries the internal randomness of the procedure, and an **estimator** maps the queries, the seed and the list of $\pm1$ outcomes to a real number.
--
--   - *Classical (Theorem 15)*: a query is an index $k\in[N]$, answered by an independent Rademacher variable of mean $v_k$.
--   - *Quantum (Theorem 14)*: a query is a pair $(c,P)$: the Pauli observable $P$ measured on a fresh copy of $\rho$ (if $c$ is `false`) or of $\sigma$ (if `true`), independently.
--
--   The success probability of a property of the estimate is $\sum_q\Pr[q]\cdot\Pr[\text{property}\mid q]$, the inner probability an exact finite sum over the outcomes.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Definition 13, p. 14; Theorems 14–15, p. 14

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

/-!
# Nonadaptive query schemes and their success probabilities (Theorems 14 and 15)

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Definition 13 (p. 14), Theorems 14 and 15
(p. 14).

A (possibly randomized) nonadaptive scheme is a law on pairs `(queries, seed)`, drawn before
any measurement: `queries` is the list of queries and `seed : ℕ` is the internal randomness of
the procedure (e.g. the coin choosing `X` or `−Y` in the reduction, p. 15). The estimator maps
the queries, the seed and the list of `±1` outcomes (bits, `false ↦ +1`) to a real estimate.

* Theorem 15 (classical): a query is an index `k ∈ [N]`; its answer is a Rademacher variable of
  mean `v_k`, independent across queries.
* Theorem 14 (quantum): a query is `(c, P)`: the Pauli observable `P` measured on a fresh copy of
  `ρ` (`c = false`) or of `σ` (`c = true`), outcome law `obsWeight`, independent across queries.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder ENNReal
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing

/-- Theorem 15's model: probability that the estimate satisfies `Good`. -/
def rademacherSuccess {N : ℕ} (law : PMF (List (Fin N) × ℕ))
    (est : List (Fin N) → ℕ → List Bool → ℝ) (v : Fin N → ℝ) (Good : ℝ → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' q : List (Fin N) × ℕ, law q * ENNReal.ofReal
    (∑ o : Fin q.1.length → Bool, (∏ i, radWeight (v (q.1.get i)) (o i)) *
      if Good (est q.1 q.2 (List.ofFn o)) then 1 else 0)

/-- Theorem 14's model: probability that the estimate satisfies `Good`. -/
def pauliPairSuccess {n : ℕ} (law : PMF (List (Bool × Pauli n) × ℕ))
    (est : List (Bool × Pauli n) → ℕ → List Bool → ℝ) (ρ σ : Op (Qubits n))
    (Good : ℝ → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' q : List (Bool × Pauli n) × ℕ, law q * ENNReal.ofReal
    (∑ o : Fin q.1.length → Bool,
      (∏ i, obsWeight (if (q.1.get i).1 then σ else ρ) (q.1.get i).2 (o i)) *
      if Good (est q.1 q.2 (List.ofFn o)) then 1 else 0)

end PauliPureTomo


