-- Prove2me | Definitions.hex_5a.hex_c5.Def_DynApproxIdx_Main_GrowthBudget17
-- name    : DynApproxIdx_Main_GrowthBudget17
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T09:10:01.366596+00:00
-- url     : https://prove2.me/theorems/5ac56010-d716-551d-b023-ee0ca6f52858
-- title:
--   The enlarged cell allowance: raw growth plus relay plus the emitted footprint
-- statement:
--   **Definition.** The cell allowance of record for one edit of the fixed-scale machine, and the constants that fund it.
--
--   $$\mathrm{emittedFootprint}(H) = 34\cdot \mathrm{relay}(H), \qquad
--   E_{17} = \mathrm{growth}(U, M) + \mathrm{relay}(H) + \mathrm{emittedFootprint}(H),$$
--   $$\mathrm{allocation}_{17} = \mathrm{initialCells} + |\sigma|\cdot E_{17} + 2M + 777, \qquad
--   K_{17}(C_0) = \max(C_0,\,10^{16}),$$
--
--   where $U = \mathrm{arenaSize}(0,1,s)$, $M = \mathrm{windowBound}(k,\sigma)$ and $H = \mathrm{levels}(0,s) = 96\lceil\log_2 s\rceil$.
--
--   **Why a sum and not a maximum.** The three terms are not alternatives: one edit both grows the raw arena, relays the parse hierarchy and emits a layer whose footprint is 34 words per relay word. Taking the maximum of the first two — the earlier definition — leaves the successor step one term short and yields only an $n+2$ ledger bound instead of $n+1$. The 34 is exactly one allocation word, 32 companion-stride words and one jobs word per allocated word.
--
--   **Why $K_{17} = 10^{16}$.** The coarse relay estimate puts the allocation coefficient at $4\cdot(35\cdot 83164538880000 + 279531) + 1762 = 1.164\times10^{16}$, which the earlier base $10^{15}$ cannot absorb. The constant is an existential in the closing interface, so raising it only weakens the real time and space budgets; it is not claimed to be sharp.
--
--   **Role.** This is the cell parameter at which the current arithmetic is proved: $\mathrm{ScaleArithmetic}(2,3,C_0,K_{17},k,s)$ and the cell-space inequality both hold at $E_{17}$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the per-edit cell growth of the fixed-scale image, subsuming DynApproxIdx_Main_ReachableSplitLedgerImage (d4d34fa8-d91b-5e36-9482-fc25228a8e75) and DynApproxIdx_Main_HistoryRoomBudget (41e15115-b212-50d5-805a-06f65d281859).

import Definitions.hex_d4.hex_d3.Def_DynApproxIdx_Main_ReachableSplitLedgerImage
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface

/-!
The cell allowance of record: raw edit growth **plus** the hierarchy relay
allowance **plus** the 34-fold emitted footprint, summed rather than maximised,
together with the uniform constant that funds it.

Definitions only.
-/

namespace DynApproxIdx.Main

open DynBrooks
open FixedScaleController (arenaSize levels)
open NativeFallbackImage (growth)
open Wave12Counting (windowBound initialCells)

namespace Wave17Counting

/-- One emitted layer's footprint: 34 words per relay word. -/
def emittedFootprint (H : ℕ) : ℕ :=
  34 * CountingAudit.hierarchyRelayAllowance H

/-- Raw edit growth, relay storage, and the full emitted footprint are summed,
not combined with `max`. -/
def growthBudget17 (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  growth (arenaSize nlevels power s) (windowBound k σ) +
    CountingAudit.hierarchyRelayAllowance (levels nlevels s) +
    emittedFootprint (levels nlevels s)

/-- The D01/D02 allocation expression at the enlarged cell allowance. -/
def allocation17 (nlevels power k s : ℕ) (σ : List Op) : ℕ :=
  initialCells nlevels s + σ.length * growthBudget17 nlevels power k s σ +
    2 * windowBound k σ + 777

/-- A uniform constant with enough room for the coarse 35-fold estimate. -/
noncomputable def baseK17 : ℝ := 10000000000000000

noncomputable def countingK17 (C₀ : ℕ) : ℝ := max (C₀ : ℝ) baseK17

end Wave17Counting

end DynApproxIdx.Main


