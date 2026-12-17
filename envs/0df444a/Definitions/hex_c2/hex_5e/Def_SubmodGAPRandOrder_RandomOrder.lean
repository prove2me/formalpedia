-- Prove2me | Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder
-- name    : SubmodGAPRandOrder_RandomOrder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:40:53.055495+00:00
-- url     : https://prove2.me/theorems/c25ec8eb-c55a-5e9d-ab5b-c782e0f63660
-- title:
--   The random-order probability space: arrival order, coin and round draws
-- statement:
--   The arrival order is a uniformly random permutation $\pi$ of the $n$ items; $Q_\ell=\{\pi(1),\dots,\pi(\ell)\}$ is the set of items revealed in the first $\ell$ rounds.
--   In each round of an assignment phase, the algorithms draw a choice $o(\ell)\in D\cup\{0\}$ (an agent or an offline vertex) with $\mathbb P[o(\ell)=d]=w_d$ and $\mathbb P[o(\ell)=0]=1-\sum_d w_d$, for weights $w\ge0$ with $\sum_d w_d\le 1$ given by the fractional solution.
--   Given $\pi$, these draws are independent across rounds (each depends only on the revealed set, the current item and fresh randomness).
--   A **run** is $(\pi,X,o)$: the permutation, a fair coin $X$ (Algorithm 2's $X\sim\mathrm{Bernoulli}(1/2)$) and the draws of all rounds; expectations and probabilities are taken over this finite probability space. The expectation over a subroutine's internal randomness is the sum against its probability mass function.
--
--   **Formalization Note** If the weights are not a sub-probability vector (never the case for a feasible fractional solution), the draw is "nothing" with probability 1.
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Section 2.2, pp. 6–7; Algorithm 1, p. 8; Algorithm 2, p. 13

import Mathlib

namespace SubmodGAPRandOrder

/-!
# The random-order probability space

Klimm and Knaack, *Submodular Welfare Maximization with Budget Constraints in the Random-Order
Model*, arXiv:2606.22520v1, Section 2.2, pp. 6–7 (random-order model, expectation "over the
random permutation and over randomized decisions of the algorithm"), Algorithm 1 (p. 8, the
random selection of `j(ℓ)`), Algorithm 2 (p. 13, the coin `X ← Bernoulli(1/2)`) and Algorithm 3
(p. 15, the random selection of `v(ℓ)`).

**Formalization Note.**
* The arrival order is `π : Equiv.Perm (Fin n)`; with 0-based round indices, `π k` is the item
  revealed in round `ℓ = k + 1` of the paper. `revealed π ℓ = {π(1), …, π(ℓ)} = Q_ℓ` is the set of
  items revealed in the first `ℓ` rounds.
* All algorithms of the paper draw, in each round `ℓ` of the assignment phase, a choice
  `o(ℓ) ∈ D ∪ {0}` (an agent `j(ℓ)` or an offline vertex `v(ℓ)`; `0` is `none`) whose law depends
  only on the revealed set `Q_ℓ` and the current item `π(ℓ)` (through the possibly randomized
  fractional solution `x̃(Q_ℓ)`), and on fresh randomness. These draws do not depend on the
  algorithm's earlier decisions, so given `π` they are independent across rounds: `drawDist`
  is their product law. All later decisions are deterministic functions of `π`, the coin `X` and
  the draws.
* A run is `(π, X, o) ∈ Perm(Fin n) × Bool × (Fin n → Option D)`. `runDist` draws `π` uniformly
  from the `n!` permutations, `X` uniformly from `Bool` (`X = true` is the paper's `X = 1`), and
  then the choices `o` from `drawDist`. Runs form a finite type, so `expect P g = ∑_r P(r) g(r)`
  and `prob P A` are finite sums.
* `selectOpt w` is the paper's selection rule: `P[o = d] = w_d` for `d ∈ D` and
  `P[o = 0] = 1 − ∑_d w_d`. It is a probability distribution exactly when `w ≥ 0` and
  `∑_d w_d ≤ 1`, which the feasibility of `x̃` guarantees ((1b), resp. the matching constraint at
  the online vertex); for any other `w` (never produced by a feasible `x̃`) it is the point mass
  at `none`.
* `pmfExpect μ g = ∑'_b μ(b) g(b)` is the expectation over the internal randomness of a
  subroutine, whose law is a probability mass function `μ` (countable support: any randomized
  computation using random bits).
-/

/-- `Q_ℓ = {π(1), …, π(ℓ)}`: the items revealed in the first `ℓ` rounds (0-based `π k` is the
item of round `k + 1`). -/
def revealed {n : ℕ} (π : Equiv.Perm (Fin n)) (ℓ : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val < ℓ)).image π

/-- The selection rule of Algorithms 1–3: choose `d ∈ D` with probability `w d` and nothing
(`none`, the paper's `0`) with probability `1 − ∑_d w d`; the point mass at `none` if `w` is not
a sub-probability vector. -/
noncomputable def selectOpt {D : Type} [Fintype D] (w : D → ℝ) : PMF (Option D) :=
  if h : (∀ d, 0 ≤ w d) ∧ ∑ d, w d ≤ 1 then
    PMF.ofFintype
      (fun o => match o with
        | some d => ENNReal.ofReal (w d)
        | none => ENNReal.ofReal (1 - ∑ d, w d))
      (by
        rw [Fintype.sum_option]
        simp only
        rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => h.1 d),
          ← ENNReal.ofReal_add (by linarith [h.2])
            (Finset.sum_nonneg (fun d _ => h.1 d))]
        simp)
  else PMF.pure none

/-- The product law of independent round choices: `P[o] = ∏_k P_k[o k]`. -/
noncomputable def drawDist {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D)) :
    PMF (Fin n → Option D) :=
  PMF.ofFintype (fun o => ∏ k, P k (o k))
    (by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
      refine Finset.prod_eq_one (fun k _ => ?_)
      have h := PMF.tsum_coe (P k)
      rwa [tsum_fintype] at h)

/-- A run of a random-order algorithm: the arrival order `π`, the coin `X` and the choices
`o(1), …, o(n)` of all rounds. -/
abbrev Run (n : ℕ) (D : Type) : Type := Equiv.Perm (Fin n) × Bool × (Fin n → Option D)

/-- The law of a run: `π` uniform over all `n!` permutations, `X ~ Bernoulli(1/2)`, then the
round choices with law `drawDist (P π)` given `π`. -/
noncomputable def runDist {n : ℕ} {D : Type} [Fintype D]
    (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D)) : PMF (Run n D) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (PMF.uniformOfFintype Bool).bind fun X =>
      (drawDist (P π)).bind fun o => PMF.pure (π, X, o)

/-- Expectation `E[g] = ∑_a P(a) g(a)` of a real function on a finite probability space. -/
noncomputable def expect {α : Type} [Fintype α] (P : PMF α) (g : α → ℝ) : ℝ :=
  ∑ a, (P a).toReal * g a

open Classical in
/-- Probability `P[A] = ∑_{a ∈ A} P(a)` of an event on a finite probability space. -/
noncomputable def prob {α : Type} [Fintype α] (P : PMF α) (A : α → Prop) : ℝ :=
  ∑ a, if A a then (P a).toReal else 0

/-- Expectation `E_μ[g] = ∑'_b μ(b) g(b)` over the internal randomness of a subroutine. -/
noncomputable def pmfExpect {β : Type} (μ : PMF β) (g : β → ℝ) : ℝ :=
  ∑' b, (μ b).toReal * g b

end SubmodGAPRandOrder


