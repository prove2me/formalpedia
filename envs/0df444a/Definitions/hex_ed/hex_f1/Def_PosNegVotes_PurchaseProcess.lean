-- Prove2me | Definitions.hex_ed.hex_f1.Def_PosNegVotes_PurchaseProcess
-- name    : PosNegVotes_PurchaseProcess
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:05.79186+00:00
-- url     : https://prove2.me/theorems/edf1d359-9a7c-505c-ba0a-3b77e1948aa9
-- title:
--   Phragmén-type purchase processes as sequences of purchase events
-- statement:
--   A **purchase process** is given by items $y$ with a set of paying voters (holders) $h(y)$ and a price $p(y)$, a cumulative income $\iota(\tau)$ that every voter has earned by time $\tau$, and an availability predicate saying which items can still be bought once a set of items has been bought. A **run** with $r$ purchases consists of items $x_0, \dots, x_{r-1}$ bought at times $0 \le t_0 \le \dots \le t_{r-1}$. Voter $i$'s money at time $\tau$ is $\iota(\tau) - \iota(\rho_i)$, where $\rho_i$ is the time of the last purchase $i$ paid for (or $0$). The run must satisfy:
--   - each $x_j$ is available after the first $j$ purchases, and its holders together hold exactly $p(x_j)$ at time $t_j$;
--   - no available item was affordable strictly between $t_{j-1}$ and $t_j$, and none holds more than its price at $t_j$ (so $x_j$ is bought at the first moment some item becomes affordable; ties are broken arbitrarily);
--   - after the last purchase no available item ever becomes affordable.
--   When $x_j$ is bought, its holders' money is reset to $0$.
--
--   **Formalization Note** This encodes the continuous-time processes of Phragmén's rule (PDF p. 5), Phragmén's rule for positive and negative votes (PDF p. 7) and Tax-Phragmén (PDF p. 16) by their sequences of purchase events. Every run is an execution under some tie-breaking.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §2, PDF p. 5; §3.1, PDF p. 7; §4.2, PDF p. 16

import Mathlib

namespace PosNegVotes

/-!
A discrete-event description of the continuous-time **Phragmén-type purchase processes** of the
paper (Phragmén's rule, §2, PDF p. 5; Phragmén's rule for positive and negative votes, §3.1,
PDF p. 7; Tax-Phragmén, §4.2, PDF p. 16). Voters earn money continuously; an item (a candidate,
or a virtual negative candidate) is bought at the first moment its holders jointly have its
price; the holders' money is then reset to `0`. Ties (several items affordable at the same
moment) are broken arbitrarily, so a process has many runs.

A run with `r` purchases is given by the purchased items `x 0, …, x (r-1)` and the purchase
times `t 0 ⩽ … ⩽ t (r-1)`; only indices `< r` matter.
-/

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- The time of the previous purchase before step `j` (`0` before the first purchase). -/
def prevTime (t : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else t (j - 1)

/-- The items bought in the first `j` steps. -/
def bought (x : ℕ → ι) (j : ℕ) : Finset ι := (Finset.range j).image x

/-- The last time before step `j` at which voter `i`'s money was reset to `0` (the time of the
last earlier purchase paid by `i`, or `0`). -/
def lastReset (holders : ι → Finset V) (x : ℕ → ι) (t : ℕ → ℝ) (i : V) (j : ℕ) : ℝ :=
  ((Finset.range j).filter (fun j' => i ∈ holders (x j'))).fold max 0 t

/-- The money that the holders of item `y` jointly hold at time `τ`, after the first `j`
purchases: `∑_{i ∈ holders y} (income τ − income (last reset of i))`, where `income τ` is the
total amount a voter has earned by time `τ`. -/
noncomputable def money (holders : ι → Finset V) (income : ℝ → ℝ) (x : ℕ → ι) (t : ℕ → ℝ)
    (y : ι) (τ : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ holders y, (income τ - income (lastReset holders x t i j))

/-- `(r, x, t)` is a **run** of the purchase process with holders `holders y` (the voters who pay
for item `y`), prices `price y`, cumulative income `income`, and availability predicate
`avail B y` (item `y` may still be bought once the items `B` have been bought):

* purchase times are nondecreasing from time `0`;
* the `j`-th purchased item `x j` is available and its holders hold exactly its price at `t j`;
* no available item was affordable strictly before `t j` (after the previous purchase), and none
  holds more than its price at `t j` (so `x j` is bought at the first moment some item becomes
  affordable; ties are broken arbitrarily);
* after the last purchase no available item ever becomes affordable (the process stops). -/
def IsPurchaseRun (holders : ι → Finset V) (price : ι → ℝ) (income : ℝ → ℝ)
    (avail : Finset ι → ι → Prop) (r : ℕ) (x : ℕ → ι) (t : ℕ → ℝ) : Prop :=
  (∀ j < r, prevTime t j ≤ t j) ∧
  (∀ j < r, avail (bought x j) (x j)) ∧
  (∀ j < r, money holders income x t (x j) (t j) j = price (x j)) ∧
  (∀ j < r, ∀ y, avail (bought x j) y →
      money holders income x t y (t j) j ≤ price y ∧
      ∀ τ, prevTime t j ≤ τ → τ < t j → money holders income x t y τ j < price y) ∧
  (∀ y, avail (bought x r) y → ∀ τ, prevTime t r ≤ τ → money holders income x t y τ r < price y)

end PosNegVotes


