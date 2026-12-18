-- Prove2me | Definitions.hex_1a.hex_44.Def_BlackBoxContracts_Algorithm2
-- name    : BlackBoxContracts_Algorithm2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:00.168828+00:00
-- url     : https://prove2.me/theorems/1a444a4a-ae47-5306-9c0e-895ffc769086
-- title:
--   Algorithm 2 (black-box lifting): candidates, prices and selection
-- statement:
--   This file fixes **Algorithm 2** of Dütting–Ezra–Feldman–Kesselheim (the black-box lifting algorithm) as explicit rational functions. It consists of three parts.
--
--   **1. Scaled prices (Algorithm 1).** Fix $n$ agents and $m$ actions, where action $j$ is owned by agent $\mathrm{owner}(j)$ and has cost $c_j\ge 0$. For a share vector $\beta\in\mathbb Q^n$, action $j$ gets the price
--
--   $$
--   p_j(\beta)=\begin{cases} c_j/\beta_{\mathrm{owner}(j)} & \text{if } \beta_{\mathrm{owner}(j)}\neq 0,\\ 0 & \text{if } \beta_{\mathrm{owner}(j)}=0 \text{ and } c_j=0,\\ +\infty & \text{if } \beta_{\mathrm{owner}(j)}=0 \text{ and } c_j\neq 0.\end{cases}
--   $$
--
--   A demand set of the reward $f$ at these prices is a pure Nash equilibrium of the contract $\beta$ (line 2 of Algorithm 1).
--
--   **2. The two candidates.** Given the contract $\alpha^\star$, Algorithm 2 builds two pairs (share vector, prices):
--
--   1. If $\sum_i\alpha^\star_i\ge 1$: both candidates are the zero contract with its scaled prices.
--   2. Otherwise, if some agent has $\alpha^\star_i>3/4$ (take the first such $i$): candidate A pays $(1+\alpha^\star_i)/2$ to agent $i$ only, with prices $c_j/((1+\alpha^\star_i)/2)$ on the actions of agent $i$ and $+\infty$ on all other actions; candidate B is the contract $2\alpha^\star$ restricted to $N\setminus\{i\}$, with its scaled prices.
--   3. Otherwise: with $B$ the bundle of Algorithm 3 (`algorithm3Bundle`), candidate A is $\tfrac76\alpha^\star$ restricted to $B$ and candidate B is $\tfrac76\alpha^\star$ restricted to $N\setminus B$, each with its scaled prices.
--
--   **3. Selection.** Given demand sets $S_A,S_B$ for the two price vectors and their values $v_A=f(S_A)$, $v_B=f(S_B)$, the algorithm returns the candidate with the larger principal utility $(1-\sum_i\beta_i)\,v$, preferring A on ties:
--
--   $$
--   \mathrm{select}=\begin{cases}(\beta^A,S_A) & \text{if } (1-\textstyle\sum_i\beta^B_i)\,v_B\le(1-\sum_i\beta^A_i)\,v_A,\\ (\beta^B,S_B) & \text{otherwise.}\end{cases}
--   $$
--
--   These definitions are what the polynomial-time oracle algorithm of Theorem 3.1 computes: two demand queries (one per candidate), two value queries, and a comparison.
--
--   **Formalization Note** Prices are `Option ℚ`, where `none` encodes the price $+\infty$. Candidates are pairs `(share vector, prices)`; `algorithm2Select` takes the candidate pair, the two demand sets and their values.
-- source:
--   Dütting–Ezra–Feldman–Kesselheim, Black-Box Lifting and Robustness Theorems for Multi-Agent Contracts, arXiv:2511.19358v1, Algorithm 1 (p. 13), Algorithm 2 (p. 15) and the proof of Theorem 3.1 (pp. 14–16)

import Mathlib
import Definitions.hex_ed.hex_24.Def_BlackBoxContracts_Algorithm3

set_option autoImplicit false

namespace BlackBoxContracts

/-- The prices of Algorithm 1 (arXiv:2511.19358v1, Algorithm 1, line 2, p. 13) for the share vector
`β`: action `j` of agent `i` costs `c_j / β_i`, where `0/0 = 0` and `c/0 = +∞` (`none`) for `c ≠ 0`. -/
def scaledPrices {n m : ℕ} (owner : Fin m → Fin n) (c : Fin m → ℚ) (β : Fin n → ℚ) :
    Fin m → Option ℚ :=
  fun j => if β (owner j) = 0 then (if c j = 0 then some 0 else none) else some (c j / β (owner j))

/-- The two candidates of Algorithm 2 (arXiv:2511.19358v1, Algorithm 2, p. 15), each a share vector
with the prices of the demand query that computes its equilibrium:
* if `∑ α⋆ ≥ 1`: twice the zero contract (any PNE of it is good enough);
* if some agent has `α⋆_i > 3/4` (`i` the first one): the contract paying `(1 + α⋆_i)/2` to `i` alone,
  with prices `c_j / α_i` on `A_i` and `+∞` elsewhere (line 5), and the contract `2α⋆` on
  `N ∖ {i}` with the prices of Algorithm 1 (line 8);
* otherwise: the contracts `(7/6) α⋆` on the bundle `B = algorithm3Bundle α⋆` and on `N ∖ B`, with
  the prices of Algorithm 1 (line 14 for both bundles of line 12). -/
def algorithm2Cands {n m : ℕ} (owner : Fin m → Fin n) (c : Fin m → ℚ) (αs : Fin n → ℚ) :
    ((Fin n → ℚ) × (Fin m → Option ℚ)) × ((Fin n → ℚ) × (Fin m → Option ℚ)) :=
  if 1 - ∑ i, αs i ≤ 0 then
    ((fun _ => 0, scaledPrices owner c fun _ => 0), (fun _ => 0, scaledPrices owner c fun _ => 0))
  else
    match (List.finRange n).find? (fun i => decide (3 / 4 < αs i)) with
    | some i =>
      ((fun j => if j = i then (1 + αs i) / 2 else 0,
        fun x => if owner x = i then some (c x / ((1 + αs i) / 2)) else none),
       (fun j => if j ∈ Finset.univ.erase i then 2 * αs j else 0,
        scaledPrices owner c fun j => if j ∈ Finset.univ.erase i then 2 * αs j else 0))
    | none =>
      ((fun j => if j ∈ algorithm3Bundle αs then 7 / 6 * αs j else 0,
        scaledPrices owner c fun j => if j ∈ algorithm3Bundle αs then 7 / 6 * αs j else 0),
       (fun j => if j ∈ Finset.univ \ algorithm3Bundle αs then 7 / 6 * αs j else 0,
        scaledPrices owner c fun j => if j ∈ Finset.univ \ algorithm3Bundle αs then 7 / 6 * αs j else 0))

/-- The output of Algorithm 2 given the demand sets `SA`, `SB` returned for the two candidates and
their values `vA = f(SA)`, `vB = f(SB)`: the candidate with the larger principal's utility
`(1 − ∑_i α_i) f(S)` (ties to the first). -/
def algorithm2Select {n m : ℕ}
    (K : ((Fin n → ℚ) × (Fin m → Option ℚ)) × ((Fin n → ℚ) × (Fin m → Option ℚ)))
    (SA SB : Finset (Fin m)) (vA vB : ℚ) : (Fin n → ℚ) × Finset (Fin m) :=
  if (1 - ∑ i, K.2.1 i) * vB ≤ (1 - ∑ i, K.1.1 i) * vA then (K.1.1, SA) else (K.2.1, SB)

end BlackBoxContracts


