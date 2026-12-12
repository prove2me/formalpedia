-- Prove2me | Definitions.hex_2a.hex_56.Def_DynApproxIdx_Main_NativePreparedNewWindowSeparatedSpan
-- name    : DynApproxIdx_Main_NativePreparedNewWindowSeparatedSpan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:10:49.460854+00:00
-- url     : https://prove2.me/theorems/2a566717-65e8-5240-8081-95ad125bde53
-- title:
--   Separated prepared windows retain the new source span after old publication
-- statement:
--   The patch source encoding has exactly three words per token. If the new source starts beyond the old table allocation and its coordinate band lies either after the old source window or below the old emitted rows, the old-side memory frame preserves both new-window pointer cells and all source words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_a4.hex_4b.Def_DynApproxIdx_Main_NativePreparedNewWindowSpanFrame

namespace DynApproxIdx.Main.NativePreparedNewWindowSeparatedSpan
open NativePreparedNewWindowSpanFrame NativeExecutePatchPair NativePatchWindowLoad
open DualPatchFringes NativeNumericFormation RangeTree.RAM SignatureArena
open DynBrooks NativeRunBoundaries

/-- When the prepared new-window source is above the expanded old table and the old writes,
the new window's complete loader span survives old-side publication. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (top words start oldLast middle : ℕ) (w : ℕ → ℕ) (side : ℕ → Bool)
    (lower upper : Edge) (xs : List ℕ) (s d : Config bits),
    WindowFrame .old top words start oldLast s d →
    DualPatchFringes.span (SignatureArena.observe s).mem (NativePatchWindowLoad.startField .new)
      middle w side lower upper xs →
    157 < top → 157 < start →
    157 < middle - 3 * lower.toList.length →
    top + words ≤ middle - 3 * lower.toList.length →
    (oldLast ≤ middle - 3 * lower.toList.length ∨
      middle + 3 * xs.length + 3 * upper.toList.length ≤ start) →
    DualPatchFringes.span (SignatureArena.observe d).mem (NativePatchWindowLoad.startField .new)
      middle w side lower upper xs

end DynApproxIdx.Main.NativePreparedNewWindowSeparatedSpan


