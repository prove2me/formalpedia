-- Prove2me | Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil
-- name    : GradDynFPA_fpaUtil
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:45.664807+00:00
-- url     : https://prove2.me/theorems/d15a3631-c27e-5664-a8c8-e1c0abbd50bd
-- title:
--   The discretised first-price auction with complete information
-- statement:
--   Section 5 (p. 19): $N$ buyers with positive integer values $v_1 \ge v_2 \ge \dots \ge v_N$ (hypotheses of the theorems); buyer $i$ bids in $B_i = \{0, 1, \dots, v_i - 1\}$ (no weak overbidding), the type `Fin (v i)`. The utility of buyer $i$ at the bid profile $b$ is
--   $$u_i(b) = \begin{cases}\dfrac{v_i - b_i}{|\arg\max_j b_j|} & i \in \arg\max_j b_j,\\ 0 & \text{otherwise,}\end{cases}$$
--   so the highest bid wins, ties are split uniformly and the winner pays its bid. Buyers are indexed by `Fin N`: the paper's buyer $k$ is `k − 1` (buyer 1 is `0`, buyer 2 is `1`, buyer 3 is `2`). Also defined: the block structure of the first-price results, in which buyers 1 and 2 form singleton learning blocks with their own step sizes and every buyer $j \ge 3$ plays arbitrarily.
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Section 5, p. 19 (PDF 19)

import Mathlib

/-!
# The discretised first-price auction with complete information

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Section 5 (p. 19), after the model of [34].

`N` buyers, indexed by `Fin N` (the paper's buyer `k` is `k − 1 : Fin N`: buyer 1 is `0`, buyer 2
is `1`, buyer 3 is `2`), with positive integer values `v₁ ≥ v₂ ≥ ⋯ ≥ v_N` (hypotheses of the
theorems). Buyer `i` bids in `Bᵢ = {0, 1, …, vᵢ − 1}`, the type `Fin (v i)` (no weak overbidding).
Given bids `b`, buyer `i` wins with the highest bid, ties are split uniformly, and the winner pays
its bid: `uᵢ(b) = (vᵢ − bᵢ)/|argmax_j b_j|` if `i ∈ argmax_j b_j`, and `0` otherwise.
-/

namespace GradDynFPA

open Finset

noncomputable section

/-- The utility of buyer `i` in the discretised first-price auction (p. 19):
`uᵢ(b) = (vᵢ − bᵢ)/|argmax_{j} b_j|` if `bᵢ = max_j b_j`, else `0`. The maximum bid is
`univ.sup (fun j => b j)` (all bids are natural numbers, so for `N ≥ 1` this is the maximum). -/
def fpaUtil {N : ℕ} (v : Fin N → ℕ) (i : Fin N) (b : ∀ j, Fin (v j)) : ℝ :=
  if ((b i : ℕ) = univ.sup (fun j => (b j : ℕ))) then
    ((v i : ℝ) - (b i : ℕ)) /
      ((univ.filter (fun j => (b j : ℕ) = univ.sup (fun k => (b k : ℕ)))).card : ℝ)
  else 0

/-- The learning blocks of the first-price results: buyers 1 and 2 (`0, 1 : Fin N`) form the
singleton blocks `0, 1 : Fin 2`, each with its own step sizes; every buyer `j ≥ 3` is in `N*`
(arbitrary play). -/
def fpaBlocks (N : ℕ) : Fin N → Option (Fin 2) :=
  fun j => if h : j.val < 2 then some ⟨j.val, h⟩ else none

end

end GradDynFPA


