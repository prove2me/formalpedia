-- Prove2me | Definitions.hex_b9.hex_f1.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindows
-- name    : DynApproxIdx_Main_NativeEditLayerBankFrameWindows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T18:16:22.927698+00:00
-- url     : https://prove2.me/theorems/b9f10ece-0fb1-539b-85c9-663921fc48a1
-- title:
--   All patch windows survive bank selection
-- statement:
--   The bank-selection stage changes only the two patch-window limits and preserves the remaining memory outside the low scratch region. Under a well-formed dual-fringe input, all edit-control words, the old and new token buffers, and the fringe edge cells remain valid after selecting the patch bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; memory framing of the edit-layer bank selector.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeEditLayerBankFrameWindows
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePatchWindowLoad
open NativeNumericFormation (wordsAt source)

/-- Bank selection preserves all edit-window memory: its controls, token buffers, and sampled
width/side cells at the two fringes. -/
def Spec : Prop :=
  ∀ {w : ℕ} (p : Plan) (c u : Config w),
    160 ≤ p.current.table →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name p.current.cut
      p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    BankFrame p c u →
    windowData p.current.U p.current.row p.current.table p.current.pass p.current.layers
      p.current.cut p.before.length p.after.length p.oldMiddle p.newMiddle
      (TemporarySideJournal.observe u).mem ∧
    wordsAt (TemporarySideJournal.observe u).mem p.oldMiddle
      (source p.current.widths p.current.sides p.before) ∧
    wordsAt (TemporarySideJournal.observe u).mem p.newMiddle
      (source p.current.widths p.current.sides p.after) ∧
    (let xs := NativeEditFringes.sequence p.decode (DualPatchFringes.form p.current.original)
     let l := NativeEditFringes.left p.op p.name (xs.take p.current.cut)
     let r := NativeEditFringes.right p.op p.name (xs.drop (p.current.cut+p.before.length))
     edgeCells p.current.arena.R (DualPatchFringes.widths p.current.U)
       (sideBase p.current.U p.current.layers p.current.row) p.oldMiddle p.before.length
       p.current.widths p.current.sides (TemporarySideJournal.observe u) l r ∧
     edgeCells p.current.arena.R (DualPatchFringes.widths p.current.U)
       (sideBase p.current.U p.current.layers p.current.row) p.newMiddle p.after.length
       p.current.widths p.current.sides (TemporarySideJournal.observe u) l r ∧
     ∀id ∈ NativeRunBoundaries.one l ++ NativeRunBoundaries.one r,
       DualPatchFringes.widths p.current.U+id < DualPatchFringes.scratch p.current.U)
end DynApproxIdx.Main.NativeEditLayerBankFrameWindows


