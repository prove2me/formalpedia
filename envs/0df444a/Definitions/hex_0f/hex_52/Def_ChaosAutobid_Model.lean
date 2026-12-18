-- Prove2me | Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model
-- name    : ChaosAutobid_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:32.409261+00:00
-- url     : https://prove2.me/theorems/0f529553-5696-5481-a9b6-e6253320fb03
-- title:
--   Autobidding instances: second-price allocation (1) with uniform ties and reserve prices, payments, utilities; reserve-price continua; systems; symmetry
-- statement:
--   A finite **autobidding instance** has $n$ autobidders, $k$ items, additive values $v_{ij} \ge 0$ and, for each item, an optional reserve price $r_j \ge 0$, which acts as an extra fictitious bidder submitting the bid $r_j$ (Remark 2.2). Under **uniform bid scaling** autobidder $i$ with multiplier $m_i$ bids $b_{ij} = m_i v_{ij}$. Each item is sold separately by the **second-price rule with uniform tie breaking**, eq. (1): every highest bidder (the reserve bidder included) gets the fraction $1/|\{\text{highest bidders}\}|$ of the item, so an item whose reserve exceeds every bid is unsold, and pays that fraction of the highest competing bid $\max_{i' \ne i} b_{i'j}$, the reserve included ($0$ if there is none). The **utility** of $i$ at the profile $m$ is the quasi-linear $u_i(m) = \sum_j v_{ij} x_{ij}(m) - \sum_j p_{ij}(m)$ (p. 8).
--
--   A **single-bidder reserve-price continuum** (Remark 2.1) is a continuum of items valued $1$ per unit by one designated autobidder only, with a nonnegative locally integrable density $\rho$ over the reserve price $p \in [0, \infty)$; with multiplier $m_i$ its owner wins the items with $p < m_i$, pays $p$, and receives $\int_{0 \le p < m_i} (1-p)\rho(p)\,dp$. An **autobidding system** is a finite instance together with finitely many continua; utilities add over items and continua. A system is **symmetric** (§4.1) if $u_i(m,\dots,m) = u_{i'}(m,\dots,m)$ for all $m > 0$ and all $i, i'$.
--
--   **Formalization Note** Bidders and items are `Fin n`, `Fin k`. A missing reserve is `none` (distinct from a reserve $0$). Highest bids are maxima taken together with $0$, which equals the maximum of the (nonnegative) bids and is $0$ for an empty set; multipliers are nonnegative throughout the paper. Ties at $p = m_i$ in a continuum are a null set.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, §2.1 pp. 6–7 (PDF 8–9), eq. (1); Remarks 2.1–2.2 p. 7 (PDF 9); utility p. 8 (PDF 10); continua pp. 11, 20, 36 (PDF 13, 22, 38); symmetry p. 16 (PDF 18)

import Mathlib

namespace ChaosAutobid

open MeasureTheory

/-- A finite autobidding instance with reserve prices (Anagnostides, Gemp, Piliouras, Spendlove,
*Chaos in Autobidding Auctions*, arXiv:2602.09118v1, §2.1 pp. 6–7 and Remark 2.2 p. 7, PDF 8–9):
`n` autobidders, `k` items, additive values `v_ij ≥ 0`, and for each item an optional reserve price
`r_j ≥ 0` (`none` = no reserve). A reserve price acts as an additional, fictitious bidder who submits
the bid `r_j` on item `j` (Remark 2.2).

**Formalization Note** Bidders are `Fin n`, items `Fin k` (0-based for the paper's `[n]`, `[k]`).
A missing reserve is `none`, which differs from a reserve of `0` (a fictitious bid `0` that can tie
with a zero bid). -/
structure Instance (n k : ℕ) where
  /-- the value `v_ij` of autobidder `i` for item `j` -/
  val : Fin n → Fin k → ℝ
  val_nonneg : ∀ i j, 0 ≤ val i j
  /-- the reserve price of item `j`, if any -/
  reserve : Fin k → Option ℝ
  reserve_nonneg : ∀ j r, reserve j = some r → 0 ≤ r

namespace Instance

variable {n k : ℕ} (I : Instance n k)

/-- Uniform bid scaling (p. 7, PDF 9): with multiplier `m_i`, autobidder `i` bids `b_ij = m_i v_ij`. -/
def bid (m : Fin n → ℝ) (i : Fin n) (j : Fin k) : ℝ := m i * I.val i j

/-- The highest bid on item `j`, the fictitious reserve bid included: the maximum of the
(nonnegative) bids `m_i v_ij` of all autobidders and of the reserve price `r_j`.

**Formalization Note** The maximum is taken over the set together with `0`; since multipliers,
values and reserves are nonnegative this is the maximum of the bids, and it is `0` when there is no
bid at all. -/
noncomputable def topBid (m : Fin n → ℝ) (j : Fin k) : ℝ :=
  (insert 0 (Finset.univ.image (fun i => I.bid m i j) ∪ (I.reserve j).toFinset)).max'
    (Finset.insert_nonempty _ _)

/-- The number of highest bids on item `j`: the autobidders whose bid equals the highest bid, plus
one if the fictitious reserve bidder also submits the highest bid. -/
noncomputable def numTop (m : Fin n → ℝ) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun i => I.bid m i j = I.topBid m j)).card +
    (if I.reserve j = some (I.topBid m j) then 1 else 0)

/-- The second-price allocation with uniform tie breaking, eq. (1) (p. 6, PDF 8): autobidder `i`
receives the fraction `1 / |{highest bidders}|` of item `j` if its bid is a highest bid, and
nothing otherwise; the fictitious reserve bidder counts among the highest bidders (so an item whose
reserve exceeds every bid stays unsold). -/
noncomputable def alloc (m : Fin n → ℝ) (i : Fin n) (j : Fin k) : ℝ :=
  if I.bid m i j = I.topBid m j then 1 / (I.numTop m j : ℝ) else 0

/-- The highest competing bid `max_{i' ≠ i} b_{i'j}` faced by autobidder `i` on item `j`, the
reserve price included (Remark 2.2).

**Formalization Note** As for `topBid`, the maximum is taken together with `0`: with no competing
bid and no reserve the price is `0` (an uncontested item is free). -/
noncomputable def compBid (m : Fin n → ℝ) (i : Fin n) (j : Fin k) : ℝ :=
  (insert 0 ((Finset.univ.erase i).image (fun i' => I.bid m i' j) ∪ (I.reserve j).toFinset)).max'
    (Finset.insert_nonempty _ _)

/-- The second-price payment, eq. (1) (p. 6, PDF 8): `p_ij(b) = x_ij(b) · max_{i' ≠ i} b_{i'j}`. -/
noncomputable def payment (m : Fin n → ℝ) (i : Fin n) (j : Fin k) : ℝ :=
  I.alloc m i j * I.compBid m i j

/-- The quasi-linear utility of autobidder `i` at the multiplier profile `m` from the finite items
(p. 8, PDF 10): `u_i(m) = Σ_j v_ij x_ij(m) − Σ_j p_ij(m)`. -/
noncomputable def utility (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (I.val i j * I.alloc m i j - I.payment m i j)

end Instance

/-- A single-bidder reserve-price continuum (Remark 2.1, p. 7, PDF 9; the constructions on pp. 11,
20, 36, PDF 13, 22, 38): a continuum of items, each valued `1` per unit by one designated autobidder
(`owner`) and by nobody else, with a density `ρ ≥ 0` of items over the reserve price `p ∈ [0, ∞)`.
The density is locally integrable on `[0, ∞)`. -/
structure Continuum (n : ℕ) where
  /-- the only autobidder who values the items of the continuum -/
  owner : Fin n
  /-- the density `ρ(p)` of items with reserve price `p` (only `p ≥ 0` is used) -/
  density : ℝ → ℝ
  density_nonneg : ∀ p, 0 ≤ density p
  integrableOn : ∀ b : ℝ, IntegrableOn density (Set.Icc 0 b)

/-- The utility that a continuum gives autobidder `i` at the multiplier profile `m`. With
multiplier `m_i` the owner bids `m_i` on every item of the continuum, wins the items whose reserve
`p` is below `m_i`, pays `p` for each, and so receives `∫_{0 ≤ p < m_i} (1 − p) ρ(p) dp` (pp. 11, 20,
36, PDF 13, 22, 38); every other autobidder receives `0`.

**Formalization Note** Items with reserve exactly `m_i` (a tie with the fictitious bidder) form a
null set and do not change the integral. -/
noncomputable def Continuum.utility {n : ℕ} (C : Continuum n) (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  if C.owner = i then ∫ p in Set.Ico 0 (m i), (1 - p) * C.density p else 0

/-- An autobidding system: a finite instance with reserve prices (`k` items) together with finitely
many single-bidder reserve-price continua (Remarks 2.1–2.2, p. 7, PDF 9). Valuations are additive and
each item is sold separately, so utilities add over the finite items and the continua. -/
structure System (n : ℕ) where
  /-- the number of finite items -/
  k : ℕ
  /-- the finite items, values and reserve prices -/
  inst : Instance n k
  /-- the number of continua -/
  ncont : ℕ
  /-- the continua -/
  cont : Fin ncont → Continuum n

/-- A finite instance as a system without continua. -/
def Instance.toSystem {n k : ℕ} (I : Instance n k) : System n :=
  ⟨k, I, 0, Fin.elim0⟩

namespace System

variable {n : ℕ} (S : System n)

/-- The quasi-linear utility `u_i(m)` of autobidder `i` at the multiplier profile `m` (p. 8, PDF 10):
the utility from the finite items plus the utility from the continua. -/
noncomputable def utility (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  S.inst.utility m i + ∑ l, (S.cont l).utility m i

/-- A symmetric system (§4.1, p. 16, PDF 18): `u_i(m, …, m) = u_{i'}(m, …, m)` for every `m > 0`
and all autobidders `i, i'`. -/
def IsSymmetric : Prop :=
  ∀ m : ℝ, 0 < m → ∀ i i' : Fin n, S.utility (fun _ => m) i = S.utility (fun _ => m) i'

end System

end ChaosAutobid


