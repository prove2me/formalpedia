-- Prove2me | Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
-- name    : AutobidInapprox_Sequence
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:35.729683+00:00
-- url     : https://prove2.me/theorems/be2d4bdb-e926-5173-9feb-31507d6e6644
-- title:
--   Second-price sequences with β-approximate time-average RoS (Definition 4.1)
-- statement:
--   For rounds $t=1,\dots,T$ ($T\ge1$), multipliers $m^{(t)}\in[1,M]^N$ and allocations $x^{(t)}\in[0,1]^{N\times S}$ form a **second-price sequence satisfying the $\beta$-approximate time-average RoS constraints** if in every round only highest bidders win, winners pay $p^{(t)}_{ij}=\max_{i'\ne i}m^{(t)}_{i'}v_{i'j}$, every item is fully allocated, and for every $i$: $\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}\ge\frac1T\sum_t\sum_jx^{(t)}_{ij}p^{(t)}_{ij}-\beta$. There are no reserve prices. Its welfare and revenue are the averages over the $T$ rounds.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Definition 4.1, pp. 18-19 (PDF 20-21)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

namespace Instance

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- Items 1-3 of Definition 4.1 (arXiv:2602.09110v1, p. 18) for the rounds `t = 1, …, T` of a
sequence `(m^{(t)}, x^{(t)})`: `m^{(t)} ∈ [1, M]^N`, `x^{(t)} ∈ [0, 1]^{N×S}`, in every round only
autobidders with the highest bid win, and every item is fully allocated. (Item 2, the second-price
payment `p^{(t)}_j = max_{i' ≠ i} m^{(t)}_{i'} v_{i'j}`, is built into `highestOther`.) Section 4 has
no reserve prices. -/
def IsAuctionSeq (T : ℕ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T,
    (∀ i, 1 ≤ m t i ∧ m t i ≤ I.M) ∧ (∀ i j, 0 ≤ x t i j ∧ x t i j ≤ 1) ∧
    (∀ i j, 0 < x t i j → I.IsTopBid (m t) i j) ∧ (∀ j, ∑ i, x t i j = 1)

/-- **A second-price sequence satisfying the `β`-approximate time-average RoS constraints**
(Definition 4.1, pp. 18-19): a positive number `T` of rounds, Items 1-3 in every round, and
Item 4: for every autobidder `i`,
`(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} ≥ (1/T) Σ_t Σ_j x^{(t)}_{ij} p^{(t)}_j − β`. -/
def IsSecondPriceSeq (T : ℕ) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) : Prop :=
  1 ≤ T ∧ I.IsAuctionSeq T m x ∧
    ∀ i, (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j ≥
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - β

/-- The welfare of a sequence: the average welfare over the `T` rounds (p. 19). -/
def seqWelfare (T : ℕ) (x : ℕ → N → S → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j

/-- The revenue of a sequence: the average revenue over the `T` rounds (p. 19). -/
def seqRevenue (T : ℕ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.highestOther (m t) i j

end Instance

end AutobidInapprox


