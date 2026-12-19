-- Prove2me | Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
-- name    : AutobidInapprox_ApproxEquilibrium
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T18:30:32.381659+00:00
-- url     : https://prove2.me/theorems/93c4f0bf-ad14-54e7-a970-c5932a1ad956
-- title:
--   $\beta$-approximate autobidding equilibrium (Definition 2.5)
-- statement:
--   This formalizes Definition 2.5 of the paper (after Li and Tang, 2024): a $\beta$-approximate autobidding equilibrium for parallel second-price auctions without reserve prices.
--
--   Let $I$ be an autobidding instance with autobidders $N$, items $S$, values $v_{ij}\ge0$ and multiplier bound $M\ge1$, and let $\beta\in\mathbb R$. A pair $(\boldsymbol m,\boldsymbol x)$ of multipliers $\boldsymbol m\in[1,M]^N$ and allocations $\boldsymbol x\in[0,1]^{N\times S}$ is a **$\beta$-approximate autobidding equilibrium** if:
--
--   1. only autobidders close enough to the highest bid win: if $x_{ij}>0$, then $m_iv_{ij}\ge(1-\beta)\,m_{i'}v_{i'j}$ for every $i'\in N$;
--   2. a winner pays the second highest bid, $p_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}$;
--   3. all goods are fully allocated: $\sum_{i}x_{ij}=1$ for every item $j$;
--   4. autobidders approximately satisfy the RoS constraint: $\sum_j x_{ij}v_{ij}\ge(1-\beta)\sum_j x_{ij}p_{ij}$;
--   5. approximately maximal pacing: unless $m_i=M$, $\sum_j x_{ij}v_{ij}\le(1+\beta)\sum_j x_{ij}p_{ij}$.
--
--   This relaxation is motivated by the fact that exact autobidding equilibria may be supported on irrational numbers. Remark 2.7 notes that the Section 3 reduction carries over to approximate equilibria.
--
--   **Formalization Note** Item 1 is stated against every competitor $i'$, which is equivalent to the paper's comparison with $\max_{i'}m_{i'}v_{i'j}$. Item 2 is built into Items 4 and 5 by charging the winner `highestOther`, the highest competing bid ($0$ if there is no other autobidder).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 2.5, p. 9 (after Li and Tang 2024)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

namespace Instance

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- **`β`-approximate autobidding equilibrium** (Definition 2.5, p. 9; Li and Tang 2024), for
parallel second-price auctions without reserve prices. Multipliers `m ∈ [1, M]^N` and allocations
`x ∈ [0, 1]^{N × S}` such that
1. only autobidders close to the highest bid win: `x_{ij} > 0` implies
   `m_i v_{ij} ≥ (1 − β) m_{i'} v_{i'j}` for every `i'`;
2. a winner pays the second highest bid `p_{ij} = max_{i' ≠ i} m_{i'} v_{i'j}` (`highestOther`);
3. every item is fully allocated, `Σ_i x_{ij} = 1`;
4. approximate RoS: `Σ_j x_{ij} v_{ij} ≥ (1 − β) Σ_j x_{ij} p_{ij}`;
5. approximately maximal pacing: unless `m_i = M`, `Σ_j x_{ij} v_{ij} ≤ (1 + β) Σ_j x_{ij} p_{ij}`. -/
def IsApproxEquilibrium (β : ℝ) (m : N → ℝ) (x : N → S → ℝ) : Prop :=
  (∀ i, 1 ≤ m i ∧ m i ≤ I.M) ∧
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
  (∀ i j, 0 < x i j → ∀ i', (1 - β) * I.bid m i' j ≤ I.bid m i j) ∧
  (∀ j, ∑ i, x i j = 1) ∧
  (∀ i, (1 - β) * ∑ j, x i j * I.highestOther m i j ≤ ∑ j, x i j * I.val i j) ∧
  (∀ i, m i ≠ I.M → ∑ j, x i j * I.val i j ≤ (1 + β) * ∑ j, x i j * I.highestOther m i j)

end Instance

end AutobidInapprox


