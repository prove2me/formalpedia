-- Prove2me | Definitions.hex_7b.hex_af.Def_TimePriorityAuction_IsSymSPNE
-- name    : TimePriorityAuction_IsSymSPNE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:41.033508+00:00
-- url     : https://prove2.me/theorems/7baf7f29-46af-571f-b15d-850e825d773b
-- title:
--   Symmetric subgame-perfect equilibrium of the full auction-submission game (reduced form)
-- statement:
--   A symmetric profile $(b,k_l,k_w)$ of the two-stage game (sealed-bid second-price auction for time priority, then the latency race) is a subgame-perfect Nash equilibrium when $(k_l,k_w)$ is a symmetric Nash equilibrium of the latency race subgame for every winner identity, and all bidders bidding $b\ge0$ is a Nash equilibrium of the second-price auction (uniform tie-breaking) whose payoffs are the continuation values: winning at price $p$ gives $u_w-p$, losing gives $u_l$.
--
--   **Formalization Note.** The full game is encoded in this reduced form, as in the proof of Proposition 3.3 (pp. 36-37).
-- source:
--   arXiv:2512.10094v3, Section 3, p. 10; Appendix A.3, pp. 36-37

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- Symmetric subgame-perfect Nash equilibrium `(b, kl, kw)` of the full auction-submission game
(arXiv:2512.10094v3, Section 3, p. 10; Appendix A.3, pp. 36-37), in reduced form.
Stage 1: every bidder bids `b ≥ 0` in the sealed-bid second-price auction (uniform
tie-breaking). Stage 2: after any auction outcome the winner plays `kw` and every loser `kl`.
Subgame perfection means:
* stage 2: `(kl, kw)` is a Nash equilibrium of the latency race subgame for every winner
  identity (`IsSymRaceNE`);
* stage 1: all bidding `b` is a Nash equilibrium of the auction whose payoffs are the stage-2
  equilibrium payoffs (win at price `p`: `u_w − p`; lose: `u_l`), bids in `[0, ∞)`. -/
def IsSymSPNE (N : ℕ) (V lam T : ℝ) (C : ℝ → ℝ) (b kl kw : ℝ) : Prop :=
  IsSymRaceNE N V lam T C kl kw ∧
  IsPureNE (Set.Ici (0 : ℝ))
    (gspPayoff N 1 (raceWinnerValue N V lam T C kl kw) (raceLoserValue N V lam T C kl kw))
    (fun _ => b)

end TimePriorityAuction


