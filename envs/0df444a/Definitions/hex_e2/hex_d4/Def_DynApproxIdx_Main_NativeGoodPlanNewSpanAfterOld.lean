-- Prove2me | Definitions.hex_e2.hex_d4.Def_DynApproxIdx_Main_NativeGoodPlanNewSpanAfterOld
-- name    : DynApproxIdx_Main_NativeGoodPlanNewSpanAfterOld
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:45:37.46815+00:00
-- url     : https://prove2.me/theorems/e2d42612-c29a-5fc2-9ada-c4f463dba0eb
-- title:
--   Fallback-separated plan new-span transport
-- statement:
--   For a plan whose alternating patch banks are placed immediately below the fallback width region, the old bank endpoint precedes the fallback-backed new source. Therefore the prepared new-window source remains readable after old-side publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the selected-bank separation and prepared-window frame lemmas for the dynamic approximate text index.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_ba.hex_6b.Def_DynApproxIdx_Main_NativeGoodFallbackPatchBankSeparation
import Definitions.hex_75.hex_39.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOldSeparated

namespace DynApproxIdx.Main.NativeGoodPlanNewSpanAfterOld
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeAdvanceEditPatchHeader NativeGoodFallbackPatchBankSeparation
open NativeGoodPreparedNewSpanAfterOldSeparated NativeRunBoundaries DualPatchFringes
open SignatureArena

/-- Instantiate new-span preservation for an edit plan whose two alternating banks sit below
the fallback-width region. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top words start parseU fallbackU phase : ℕ)
    (p : Plan) (w : ℕ → ℕ) (side : ℕ → Bool)
    (before after : DynBrooks.Config bits),
    p.current.U = parseU → p.current.pass = phase →
    p.bank = NativeGoodFallbackPatchBankSeparation.bank parseU fallbackU →
    WindowFrame .old top words start p.left.limit before after →
    DualPatchFringes.span (SignatureArena.observe before).mem (NativePatchWindowLoad.startField .new)
      p.newMiddle w side p.edges.lower p.edges.upper p.after →
    parseU + 1 ≤ fallbackU → 2 ≤ parseU → p.edges.lower.toList.length ≤ 1 →
    top + words ≤ parseU → NativeEnterRejectedMode.middle fallbackU ≤ p.newMiddle →
    157 < top → 157 < start →
    DualPatchFringes.span (SignatureArena.observe after).mem (NativePatchWindowLoad.startField .new)
      p.newMiddle w side p.edges.lower p.edges.upper p.after

end DynApproxIdx.Main.NativeGoodPlanNewSpanAfterOld


