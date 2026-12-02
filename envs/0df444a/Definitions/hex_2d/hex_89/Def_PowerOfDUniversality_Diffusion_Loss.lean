-- Prove2me | Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss
-- name    : PowerOfDUniversality_Diffusion_Loss
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T09:12:24.08076+00:00
-- url     : https://prove2.me/theorems/2d89dd14-c946-5e6b-8b5f-596d7073a567
-- title:
--   Number of discarded tasks $L^\Pi$ under a mark-based dispatch rule
-- statement:
--   Fix $N$ servers with buffer size $b\in\mathbb N\cup\{\infty\}$, an initial occupancy state $Q(0)$, a sequence of marks $M_1,M_2,\dots$ of the uniformized clock, and a mark-based dispatch rule $\Pi$ that sends an arrival with mark $m$ to ordered position $\mathrm{pos}(m)$. Let $Q^{(r)}$ be the state after the first $r$ events. For the paper's stack picture (§3.1), the **number of discarded tasks** after $n$ events is
--
--   $$L^\Pi(n)=\#\Bigl\{\,1\le r\le n:\ M_r\text{ is an arrival and } I_{Q^{(r-1)}}\bigl(\mathrm{pos}(M_r)\bigr)\ge b\,\Bigr\},$$
--
--   where $I_Q(c)=\max\{i\ge0: Q_i\ge N-c+1\}$ is the queue length of the $c$-th ordered server. An arriving task that lands on a stack already holding $b$ tasks is discarded and placed on the stack $L^\Pi$ of discarded items, where it stays forever; update (3.3) then leaves the occupancy state unchanged.
--
--   The quantity $\sum_{i\ge m}Q_i^\Pi+L^\Pi$ is the one ordered in Proposition 3.1 and Corollary 3.3, so $L^\Pi$ is needed to state the stack comparisons between JSQ, CJSQ$(n)$ and MJSQ$(n)$.
--
--   **Formalization Note** The count is defined recursively along the event recursion `stateAfterRule`, so it refers to the same states as the S-coupled occupancy process `occupancyProcessRule`.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §3.1, p. 12 (stack of discarded items L^Π) and update (3.3), p. 11

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

namespace PowerOfDUniversality.Diffusion

/-!
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, §3.1 (p. 12): the stack of
discarded items. An arriving task routed to an ordered server whose queue already holds `b` tasks
is discarded (an overflow event) and "added to a special stack `L^Π` of discarded items, where it
stays forever".
-/

/-- The **number of discarded tasks** `L^Π` after the first `n` events of the uniformized chain
under the dispatch rule `pos`, from `Q₀`, with marks `M` (event number `r ≥ 1` uses `M r`): event
`r` is an overflow when it is an arrival routed to ordered position `pos (M r)` whose queue length
`I(pos (M r))` in the current state is not below the buffer size `b`, the case in which update (3.3)
leaves the state unchanged. -/
noncomputable def lossAfterRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (M : ℕ → Mark) : ℕ → ℕ
  | 0 => 0
  | n + 1 => lossAfterRule b N pos Q₀ M n +
      if (M (n + 1)).arrival = true ∧
          ¬ (((orderedLen N (stateAfterRule b N pos Q₀ M n) (pos (M (n + 1))) : ℕ) : ℕ∞) < b)
      then 1 else 0

end PowerOfDUniversality.Diffusion


