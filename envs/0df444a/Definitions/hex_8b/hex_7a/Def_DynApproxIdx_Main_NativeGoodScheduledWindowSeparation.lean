-- Prove2me | Definitions.hex_8b.hex_7a.Def_DynApproxIdx_Main_NativeGoodScheduledWindowSeparation
-- name    : DynApproxIdx_Main_NativeGoodScheduledWindowSeparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T11:06:32.334803+00:00
-- url     : https://prove2.me/theorems/8b7ae0da-2f46-5874-a4b5-82559f12f545
-- title:
--   The scheduled fallback bank separates each old window from its new source
-- statement:
--   For every level in the phase-adjusted fallback-bank schedule, assume the plan uses the scheduled arena, pass, and bank, its new midpoint equals the fallback midpoint, and its lower edge has at most one token. Then the old window's limit is no greater than the new window's source.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window geometry for Theorem 1.1.

import Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity

namespace DynApproxIdx.Main.NativeGoodScheduledWindowSeparation
open NativeGoodScheduledOldStartCapacity NativeExecuteEditLayer NativeExecutePatchPair
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries
open NativeAdvanceEditPatchHeader NativeEmitParentPatch NativeEnterRejectedMode

/-- In the scheduled bank phase, the old window ends before the new window's source. -/
def Spec : Prop :=
  ∀ (b s power fallbackU H : ℕ) (p : ℕ → Plan),
    2 ≤ s → 1 ≤ power → 10*b+100 ≤ power →
    arenaSize b power s+1 ≤ fallbackU → H ≤ 6*(b+16)*s →
    (∀ j, j < H → (p j).current.U = arenaSize b power s ∧
      (p j).current.pass = j ∧
      (p j).bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j ∧
      (p j).newMiddle = middle fallbackU ∧ (p j).edges.lower.toList.length ≤ 1) →
    ∀ j, j < H → (p j).left.limit ≤ (p j).right.source

end DynApproxIdx.Main.NativeGoodScheduledWindowSeparation


