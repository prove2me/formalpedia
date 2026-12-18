-- Prove2me | Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
-- name    : TimePriorityAuction_gspPayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:20.031289+00:00
-- url     : https://prove2.me/theorems/860c4ad8-9cdb-566e-94cd-f244ea5968fb
-- title:
--   Sealed-bid generalized second-price auction with uniform tie-breaking (second-price auction when one slot)
-- statement:
--   In the generalized second-price auction with $n_w$ slots, the $n_w$ highest bids win and the $i$-th highest bidder pays the $(i+1)$-th highest bid; ties are broken uniformly at random. Bidder $i$'s expected payoff averages, over all rankings consistent with the bids (uniformly), the value $u_w-\text{price}$ when $i$ is ranked among the first $n_w$ and $u_l$ otherwise. With $n_w=1$ this is the sealed-bid second-price auction of Section 3.
-- source:
--   arXiv:2512.10094v3, Section 5, p. 16 (and Section 3, p. 10)

import Mathlib

set_option autoImplicit false

namespace TimePriorityAuction

open Classical in
/-- Expected payoff of bidder `i` in the sealed-bid generalized second-price auction with `nw`
priority slots (arXiv:2512.10094v3, Section 5, p. 16; with `nw = 1` it is the sealed-bid
second-price auction of Section 3, p. 10): the `nw` highest bids win, the bidder in position `p`
(`0`-indexed, `p < nw`) pays the bid in position `p + 1`, and ties are broken uniformly at random.

A ranking is a permutation `σ` (position ↦ bidder) listing the bids in non-increasing order;
uniform tie-breaking draws a ranking uniformly among those consistent with the bids. A winner
gets its continuation value `uw` minus its price, a loser gets `ul`. -/
noncomputable def gspPayoff (N nw : ℕ) (uw ul : ℝ) (i : Fin N) (b : Fin N → ℝ) : ℝ :=
  let R := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    (fun σ => ∀ p q : Fin N, p ≤ q → b (σ q) ≤ b (σ p))
  (∑ σ ∈ R,
      (if (σ.symm i).val < nw then
        uw - (if h : (σ.symm i).val + 1 < N then b (σ ⟨(σ.symm i).val + 1, h⟩) else 0)
      else ul)) / (R.card : ℝ)

end TimePriorityAuction


