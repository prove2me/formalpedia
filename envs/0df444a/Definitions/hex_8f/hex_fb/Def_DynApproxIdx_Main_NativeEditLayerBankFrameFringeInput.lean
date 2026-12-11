-- Prove2me | Definitions.hex_8f.hex_fb.Def_DynApproxIdx_Main_NativeEditLayerBankFrameFringeInput
-- name    : DynApproxIdx_Main_NativeEditLayerBankFrameFringeInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T19:03:05.076656+00:00
-- url     : https://prove2.me/theorems/8ffb1b30-59c7-55a1-b9d8-de911cc3fb0f
-- title:
--   Bank selection preserves the full parse-image edit input
-- statement:
--   For a selected parse level whose dictionary records lie above the permanent source floor, selecting its patch bank preserves the edit input needed by the two-fringe update. The input includes the controller words, both serialized edit windows, fringe width and side cells, tree health, root and lookup readiness, and dictionary placement.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217. Fixed-scale approximate indexing; memory framing of the edit-layer bank selector and high-water parse image.

import Definitions.hex_b9.hex_f1.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindows

namespace DynApproxIdx.Main.NativeEditLayerBankFrameFringeInput
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePatchWindowLoad

/-- A parse image with a high-water mark retains the complete dual-fringe precondition after
the bank selector changes only the two window limits. -/
def Spec : Prop :=
  ∀ {w : ℕ} (p : Plan) (c u : Config w),
    160 ≤ p.current.table →
    DirectoryParseRepair.highReady (DirectoryParseRepair.minSource p.current.table p.current.layers)
      p.current.old →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name p.current.cut
      p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    BankFrame p c u →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name p.current.cut
      p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe u)
end DynApproxIdx.Main.NativeEditLayerBankFrameFringeInput


