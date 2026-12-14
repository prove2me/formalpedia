-- Prove2me | Definitions.hex_41.hex_e1.Def_DynApproxIdx_Main_HistoryRoomBudget
-- name    : DynApproxIdx_Main_HistoryRoomBudget
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:10:47.809147+00:00
-- url     : https://prove2.me/theorems/41e15115-b212-50d5-805a-06f65d281859
-- title:
--   Split room budget: history-indexed dictionary allowance and residual window bound
-- statement:
--   **Definition.** For a residual parameter $k$ and a sequence $\sigma$ of edits and queries, the *residual window bound* is
--   $$\mathrm{windowBound}(k,\sigma) = \mathrm{maxLen}(k,\sigma) + k + 1,$$
--   where $\mathrm{maxLen}$ is the largest text length reached by $\sigma$. A residual pattern of a Hamming query has at most $|T|$ letters and one of an edit query at most $|T|+k$, so $|T|+k$ is the sharp window that a stored text snapshot must support; the extra $1$ is the room the native splice needs beyond the window.
--
--   **Definition.** The *history name bound* at history length $N$ is
--   $$\mathrm{historyNameBound}(N) = \lfloor \log_2 (N+2) \rfloor + 1 .$$
--   It bounds the logarithm of the number of interned table names after $N$ edit operations, because deleted letters stay interned and each edit introduces at most one new name — so the count is governed by the *history*, not by the current text length.
--
--   **Definition.** The *split room budget* separates the two quantities a handler needs:
--   $$\mathrm{historyRoomBudget}(M,N) = 1100\cdot \mathrm{spliceBound}(M)^2 + 8M + 64 + 1120\cdot \mathrm{historyNameBound}(N)^2 .$$
--   The first group of terms funds one native sequence splice together with its header and pointer words (the $\mathrm{spliceBound}$ term is the platform's splice allowance); the last term funds the interned-name table at scale $1120$ words per squared name logarithm. Keeping arena room and nonzero-cell growth in two separate parameters is what makes the resident image satisfiable: a single constant cannot both fund an arena of $\Theta(s)$ words and dominate the $\Theta(\log^4 s)$ cells an edit adds.
--
--   **Role.** These are the two numeric parameters of the split-ledger invariant of the dynamic index: the room budget is compared against the arena width in `ArenaReserve`, and the window bound against text lengths and pattern lengths in the residual regime.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; residual-query window and history-indexed dictionary allowance of the fixed-scale machine (Section on the persistent image).

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage

/-!
Definition candidate: history-indexed dictionary allowance and the split room budget.
This file asserts no allocation bound, arena bound, stability, or handler claim.
-/
namespace DynApproxIdx.Main.Wave12Counting

open DynBrooks

/-- The repaired residual-query window bound. -/
def windowBound (k : ℕ) (σ : List Op) : ℕ := maxLen k σ + k + 1

end DynApproxIdx.Main.Wave12Counting

namespace DynApproxIdx.Main.Wave12Edit

open DynBrooks
open NativeFallbackImage (spliceBound)

/-- Dictionary allowance when at most `N` edit operations have occurred. -/
def historyNameBound (N : ℕ) : ℕ := Nat.log 2 (N + 2) + 1

/-- Separate allowances for sequence splicing and dictionary interning. -/
def historyRoomBudget (M N : ℕ) : ℕ :=
  1100 * (spliceBound M) ^ 2 + 8 * M + 64 +
    1120 * (historyNameBound N) ^ 2

end DynApproxIdx.Main.Wave12Edit


