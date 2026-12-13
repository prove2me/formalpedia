-- Prove2me | Definitions.hex_64.hex_7d.Def_DynApproxIdx_Main_NativeGoodPlanReadyNewWindowGeometry
-- name    : DynApproxIdx_Main_NativeGoodPlanReadyNewWindowGeometry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:51:07.247181+00:00
-- url     : https://prove2.me/theorems/647d14ee-f8c8-5d91-a354-aaf87d32b2f3
-- title:
--   Plan-level new-window bank geometry and frame
-- statement:
--   For a plan using the phase-adjusted fallback-centered bank and an exact fallback middle coordinate, the prepared new-window span survives old publication. The old bank endpoint precedes the source and the new bank has enough room for the loader's 9-word-per-row capacity requirement.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the fallback patch-bank window and prepared-span transport lemmas for the dynamic approximate text index.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_98.hex_54.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankWindow
import Definitions.hex_75.hex_39.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOldSeparated

namespace DynApproxIdx.Main.NativeGoodPlanReadyNewWindowGeometry
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeGoodFallbackPatchBankWindow NativeGoodPreparedNewSpanAfterOldSeparated
open NativeAdvanceEditPatchHeader NativeRunBoundaries DualPatchFringes SignatureArena

/-- For a concrete plan using the phase-adjusted fallback bank, preserve the prepared new span
and obtain the old/new endpoint and 9-word source-capacity inequalities. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top words start parseU fallbackU phase n : ℕ)
    (p : Plan) (w : ℕ → ℕ) (side : ℕ → Bool)
    (before after : DynBrooks.Config bits),
    p.current.U = parseU → p.current.pass = phase →
    p.bank = NativeGoodFallbackPatchBankWindow.bank parseU fallbackU phase →
    p.newMiddle = NativeEnterRejectedMode.middle fallbackU →
    WindowFrame .old top words start p.left.limit before after →
    DualPatchFringes.span (SignatureArena.observe before).mem (NativePatchWindowLoad.startField .new)
      p.newMiddle w side p.edges.lower p.edges.upper p.after →
    n = (NativeRunBoundaries.narrow p.edges.lower p.edges.upper p.after).length →
    parseU + 1 ≤ fallbackU → 2 ≤ parseU → p.edges.lower.toList.length ≤ 1 →
    9*n + 4 ≤ parseU → top + words ≤ parseU → 157 < top → 157 < start →
    DualPatchFringes.span (SignatureArena.observe after).mem (NativePatchWindowLoad.startField .new)
      p.newMiddle w side p.edges.lower p.edges.upper p.after ∧
    p.left.limit ≤ p.right.source ∧ p.right.source + 9*n ≤ p.right.limit

end DynApproxIdx.Main.NativeGoodPlanReadyNewWindowGeometry


