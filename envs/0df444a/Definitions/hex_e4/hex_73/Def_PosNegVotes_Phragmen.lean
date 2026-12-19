-- Prove2me | Definitions.hex_e4.hex_73.Def_PosNegVotes_Phragmen
-- name    : PosNegVotes_Phragmen
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:56.320466+00:00
-- url     : https://prove2.me/theorems/e4734e1c-6e15-5b01-bcba-3df9d3c0330b
-- title:
--   Phragmén's rule for positive and negative votes
-- statement:
--   **Phragmén's rule for positive and negative votes.** All voters earn money continuously at rate $1$ from time $0$. A positive candidate $c$ can be bought by its approvers $A_c$, a negative candidate $\neg c$ by its disapprovers $D_c$, each for one unit, as long as neither $c$ nor $\neg c$ has been bought and fewer than $k$ positive candidates have been bought. When the holders of an item jointly have one unit, the item is bought and their money is reset to $0$; buying $c$ removes $\neg c$ and vice versa. The process continues until every candidate is decided or $k$ positive candidates are selected. A committee $W$ is **an outcome returned by Phragmén's rule** if it is the set of positive candidates bought in some run (ties broken arbitrarily).
--
--   **Formalization Note** A run of the purchase process with income $\tau \mapsto \tau$ and unit prices. The outcome is evaluated on its complete outcome $P(W)$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §3.1, PDF p. 7

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election
import Definitions.hex_ed.hex_f1.Def_PosNegVotes_PurchaseProcess

namespace PosNegVotes

namespace Election

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (E : Election V C)

/-- The voters who pay for an item of `C ∪ ¬C`: the approvers `A_c` pay for the positive
candidate `c` (`Sum.inl c`), the disapprovers `D_c` pay for the negative candidate `¬c`
(`Sum.inr c`) (§3.1, PDF p. 7). -/
def posNegHolders : C ⊕ C → Finset V
  | .inl c => E.approvers c
  | .inr c => E.disapprovers c

/-- Availability in **Phragmén's rule for positive and negative votes** (§3.1, PDF p. 7): an item
`c` or `¬c` can be bought while neither `c` nor `¬c` has been bought and fewer than `k` positive
candidates have been bought (the process stops once `k` positive candidates are selected, or
once every candidate is decided). -/
def phragmenAvail (B : Finset (C ⊕ C)) (y : C ⊕ C) : Prop :=
  Sum.inl (Sum.elim id id y) ∉ B ∧ Sum.inr (Sum.elim id id y) ∉ B ∧ B.toLeft.card < E.k

/-- `W` is **an outcome returned by Phragmén's rule for positive and negative votes** (§3.1,
PDF p. 7): every voter earns money at rate `1` from time `0`; buying `c` (paid by `A_c`) or `¬c`
(paid by `D_c`) costs one unit, resets its payers' money to `0` and removes the complementary
item; the process continues until every candidate is decided or `k` positive candidates are
selected. `W` is the set of selected positive candidates of some run (ties broken arbitrarily).

**Formalization Note** The continuous-time process is encoded by its sequence of purchase
events (`IsPurchaseRun` with income `τ ↦ τ` and unit prices). The outcome is evaluated on the
complete outcome `P(W)` (§3, PDF p. 6). -/
def IsPhragmenOutcome (W : Finset C) : Prop :=
  ∃ (r : ℕ) (x : ℕ → C ⊕ C) (t : ℕ → ℝ),
    IsPurchaseRun E.posNegHolders (fun _ => 1) id E.phragmenAvail r x t ∧
      W = (bought x r).toLeft

end Election

end PosNegVotes


