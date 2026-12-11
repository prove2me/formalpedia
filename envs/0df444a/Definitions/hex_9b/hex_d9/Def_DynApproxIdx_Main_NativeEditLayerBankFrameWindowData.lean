-- Prove2me | Definitions.hex_9b.hex_d9.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindowData
-- name    : DynApproxIdx_Main_NativeEditLayerBankFrameWindowData
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T17:50:28.393662+00:00
-- url     : https://prove2.me/theorems/9bd96611-c753-5b80-9fab-2f028a75a185
-- title:
--   Edit window controls survive patch-bank selection
-- statement:
--   The bank-selection stage changes only the two patch-window limits and preserves the remaining memory outside the low scratch region. When the directory begins at the permanent region, all cells encoding the current edit windows and the five-word pass row are preserved. Thus the controller's window-data predicate transfers across bank selection.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; memory framing of the edit-layer bank selector.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeEditLayerBankFrameWindowData
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePatchWindowLoad

/-- Selecting the two patch-bank limits preserves the controller words and directory row
that describe the edit windows. -/
def Spec : Prop :=
  ∀ {w : ℕ} (p : Plan) (c u : Config w),
    160 ≤ p.current.table →
    windowData p.current.U p.current.row p.current.table p.current.pass p.current.layers
      p.current.cut p.before.length p.after.length p.oldMiddle p.newMiddle
      (TemporarySideJournal.observe c).mem →
    BankFrame p c u →
    windowData p.current.U p.current.row p.current.table p.current.pass p.current.layers
      p.current.cut p.before.length p.after.length p.oldMiddle p.newMiddle
      (TemporarySideJournal.observe u).mem
end DynApproxIdx.Main.NativeEditLayerBankFrameWindowData


