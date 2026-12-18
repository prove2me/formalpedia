-- Prove2me | Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
-- name    : AutobidInapprox_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:33.456727+00:00
-- url     : https://prove2.me/theorems/a14962a7-57e3-57a5-abd0-61a806b04a55
-- title:
--   Autobidding instances with reserve prices and autobidding equilibrium (Definition 2.1)
-- statement:
--   An **autobidding instance** has a finite set of autobidders $N$, a finite set of items $S$, values $v_{ij}\ge 0$, a multiplier bound $M\ge 1$, item reserve prices $r_j\ge0$ (Remark 2.2) and signals $\mathrm{sig}_{ij}\ge 0$ used as bidder-specific reserve prices (Definition 3.16); a *plain* instance has $r=0$ and $\mathrm{sig}=0$. Budgets are infinite and RoS targets are $1$. Under multipliers $m$, autobidder $i$ bids $m_iv_{ij}$ on item $j$; it faces the reserve $\rho_{ij}=\max(r_j,\mathrm{sig}_{ij})$ and, if it wins, pays per unit $p_{ij}=\max\big(\rho_{ij},\max_{i'\ne i}m_{i'}v_{i'j}\big)$ (the maximum over no competitor is $0$). The instance $\eta I$ rescales every value by $\eta$.
--
--   $(m,x)$ with $m\in[1,M]^N$, $x\in[0,1]^{N\times S}$ is an **autobidding equilibrium** if
--   1. $x_{ij}>0$ implies that $m_iv_{ij}=\max_{i'}m_{i'}v_{i'j}$ and $m_iv_{ij}\ge\rho_{ij}$;
--   2. winners pay $p_{ij}$;
--   3. $\sum_i x_{ij}\le 1$, with equality unless every highest bidder $i$ on $j$ has $0<\rho_{ij}$ and $m_iv_{ij}\le\rho_{ij}$ (then the fictitious reserve bidder of Remark 2.2 is also a highest bidder and the rest stays unsold);
--   4. RoS: $\sum_j x_{ij}p_{ij}\le\sum_j x_{ij}v_{ij}$ for all $i$;
--   5. maximal pacing: if $m_i\ne M$ then $\sum_j x_{ij}v_{ij}=\sum_j x_{ij}p_{ij}$.
--
--   For a plain instance with at least one autobidder this is exactly Definition 2.1.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Section 2, Definition 2.1 and Remark 2.2, pp. 7-8 (PDF 9-10); footnote 9, p. 17 (PDF 19)

import Mathlib

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Autobidding instance** (Anagnostides–Gemp–Piliouras–Spendlove, arXiv:2602.09110v1, Section 2,
pp. 7-8). A finite set of autobidders `N` and a finite set of items `S`; `val i j = v_{ij} ≥ 0` is the
value of autobidder `i` for item `j`; `M ≥ 1` is the upper bound on the multipliers
(Definition 2.1). Budgets are `+∞` and every RoS target is `τ_i = 1` (p. 7), so they are not
recorded.

Two kinds of reserve prices are carried, both `0` for a plain instance:
* `reserve j` — the reserve price attached to item `j` (Remark 2.2, p. 8; Tables 2, 3), thought of
  as an extra bidder bidding that fixed price;
* `signal i j` — the signal `sig_{ij}` that is used as autobidder `i`'s reserve price on item `j`
  (Definition 3.16 and the paragraph after it, p. 17).
When both are present the reserve faced by `i` on `j` is their maximum (footnote 9, p. 17). -/
structure Instance (N S : Type) where
  /-- `val i j = v_{ij}`, the value of autobidder `i` for item `j`. -/
  val : N → S → ℝ
  /-- The upper bound `M` on the multipliers. -/
  M : ℝ
  /-- Item reserve prices (`0` = no reserve price). -/
  reserve : S → ℝ
  /-- Bidder-specific reserve prices given by signals (`0` = no signal reserve). -/
  signal : N → S → ℝ

namespace Instance

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- Standing assumptions on an instance: nonnegative values, `M ≥ 1` (so that `[1, M]` is
nonempty), and nonnegative reserve prices and signals. -/
def Valid : Prop :=
  (∀ i j, 0 ≤ I.val i j) ∧ 1 ≤ I.M ∧ (∀ j, 0 ≤ I.reserve j) ∧ ∀ i j, 0 ≤ I.signal i j

/-- A plain instance `I = (N, S, {v_{ij}})` of Section 2: no reserve prices and no signals. -/
def NoReserve : Prop := (∀ j, I.reserve j = 0) ∧ ∀ i j, I.signal i j = 0

/-- The instance `I'` obtained from `I` by rescaling every value by `η` (Claim 2.3). -/
def scale (η : ℝ) : Instance N S :=
  { val := fun i j => η * I.val i j, M := I.M, reserve := I.reserve, signal := I.signal }

/-- Uniform bid scaling: under multipliers `m`, autobidder `i` bids `m_i · v_{ij}` on item `j`. -/
def bid (m : N → ℝ) (i : N) (j : S) : ℝ := m i * I.val i j

/-- The highest bid on item `j` among the autobidders other than `i`,
`max_{i' ≠ i} m_{i'} v_{i'j}`; it is `0` when `i` is the only autobidder. -/
def highestOther (m : N → ℝ) (i : N) (j : S) : ℝ :=
  (Finset.univ.erase i).fold max 0 (fun i' => I.bid m i' j)

/-- The reserve price faced by autobidder `i` on item `j`: the larger of the item's reserve price
and `i`'s signal (footnote 9, p. 17). -/
def effReserve (i : N) (j : S) : ℝ := max (I.reserve j) (I.signal i j)

/-- The second price paid per unit of item `j` by a winner `i`: the highest competing bid, or the
reserve price faced by `i` if that is larger. Without reserve prices this is
`p_j = max_{i' ≠ i} m_{i'} v_{i'j}` (Definition 2.1, Item 2). -/
def price (m : N → ℝ) (i : N) (j : S) : ℝ := max (I.effReserve i j) (I.highestOther m i j)

/-- Autobidder `i` has the highest bid on item `j`: `m_i v_{ij} = max_{i'} m_{i'} v_{i'j}`. -/
def IsTopBid (m : N → ℝ) (i : N) (j : S) : Prop := ∀ i', I.bid m i' j ≤ I.bid m i j

/-- **Autobidding equilibrium** (Definition 2.1, p. 8; Li and Tang 2024), with the reserve prices
of Remark 2.2 and Definition 3.16. A pair `(m, x)` of multipliers `m ∈ [1, M]^N` and allocations
`x ∈ [0, 1]^{N × S}` such that
1. only autobidders with the highest bid win: `x_{ij} > 0` implies `m_i v_{ij} = max_{i'} m_{i'} v_{i'j}`,
   and the bid clears the reserve price faced by `i`;
2. a winner pays the second highest bid (or its reserve price): `price m i j`;
3. every item is fully allocated, `Σ_i x_{ij} = 1`; a fraction of an item may stay unsold only when
   every highest bidder bids at most a positive reserve price it faces (the fictitious reserve
   bidder of Remark 2.2 is then among the highest bidders);
4. RoS: `Σ_j x_{ij} v_{ij} ≥ Σ_j x_{ij} p_{ij}` for every `i`;
5. maximal pacing: unless `m_i = M`, `Σ_j x_{ij} v_{ij} = Σ_j x_{ij} p_{ij}`.
For an instance with `NoReserve` the reserve clauses are void (a zero reserve is no reserve) and this
is exactly Definition 2.1 whenever there is at least one autobidder. -/
def IsEquilibrium (m : N → ℝ) (x : N → S → ℝ) : Prop :=
  (∀ i, 1 ≤ m i ∧ m i ≤ I.M) ∧
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
  (∀ i j, 0 < x i j → I.IsTopBid m i j ∧ I.effReserve i j ≤ I.bid m i j) ∧
  (∀ j, ∑ i, x i j ≤ 1 ∧
    (∑ i, x i j < 1 → ∀ i, I.IsTopBid m i j → 0 < I.effReserve i j ∧ I.bid m i j ≤ I.effReserve i j)) ∧
  (∀ i, ∑ j, x i j * I.price m i j ≤ ∑ j, x i j * I.val i j) ∧
  (∀ i, m i ≠ I.M → ∑ j, x i j * I.val i j = ∑ j, x i j * I.price m i j)

end Instance

end AutobidInapprox


