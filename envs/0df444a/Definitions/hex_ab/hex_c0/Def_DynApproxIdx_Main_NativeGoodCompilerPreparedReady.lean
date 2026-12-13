-- Prove2me | Definitions.hex_ab.hex_c0.Def_DynApproxIdx_Main_NativeGoodCompilerPreparedReady
-- name    : DynApproxIdx_Main_NativeGoodCompilerPreparedReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:02:34.749772+00:00
-- url     : https://prove2.me/theorems/abc0b0dc-baa7-5260-942e-0745e56e1dcc
-- title:
--   The ordinary patch callback and image floor give the compiler's prepared callback
-- statement:
--   Given a persistent no-letter image at a selected level, stable scans and bank selection, ordinary old/new patch readiness, and identification of the compiler plan's dictionary and root with the selected level, construct the full origin-aware prepared callback for the compiler schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and paired patch compiler readiness contract.

import Definitions.hex_49.hex_d0.Def_DynApproxIdx_Main_NativeGoodPreparedOriginFloorFromBankFrame
import Definitions.hex_6b.hex_37.Def_DynApproxIdx_Main_NativeGoodPreparedReadyFromFacts
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeGoodCompilerPreparedReady
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit
open NativeExecuteEditLayer NativeParseLevelsCompilerScheduleReadyNoLetter
open NativeGoodPreparedOriginFloorFromBankFrame NativeGoodPreparedReadyFromFacts
open NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes RangeTree.RAM
open SignatureArena SignatureProvenance

/-- Package ordinary old/new readiness with the image-derived signature floor into the full
prepared callback for a selected compiler-plan level. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (c : DynBrooks.Config w) (p : NativeExecuteEditLayer.Plan)
    (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (j : ℕ) (op : FragmentPass)
    (i bo bn : ℕ) (before after : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
    160 ≤ U → top ≤ U → j < H →
    p.op = op → p.current.U = U → p.current.cut = i → p.oldMiddle = bo → p.newMiddle = bn →
    p.current.original = xs j → p.decode = decs j → p.name = names j →
    p.before = before → p.after = after → p.current.widths = width → p.current.sides = side →
    p.dictionary = xs j →
    (∀ z : DynBrooks.Config w,
      p.root = (TemporarySideJournal.observe z).mem (rowAddress D j)) →
    DualPatchFringes.scratch U + 67 ≤ bo - 3 →
    DualPatchFringes.scratch U + 67 ≤ bn - 3 →
    (∀ (d : DynBrooks.Config w), (∀ k, 128 ≤ k → d.mem k = c.mem k) →
      d.coinPos = c.coinPos →
      ∀ (v : DynBrooks.Config w), NativeExecuteEditLayer.BankFrame p d v →
      ∀ z : DynBrooks.Config w,
        NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
          p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
          (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
        NativeExecutePatchPair.Ready σ p.radix p.current.top p.root .old p.edges p.left
          p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
        NativeExecutePatchPair.ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right
          p.current.widths p.current.sides p.dictionary p.vocabulary z) →
    ∀ (d : DynBrooks.Config w), (∀ k, 128 ≤ k → d.mem k = c.mem k) →
      d.coinPos = c.coinPos →
      ∀ (v : DynBrooks.Config w), NativeExecuteEditLayer.BankFrame p d v →
      ∀ z : DynBrooks.Config w,
        NativeParseLevelsCompilerScheduleReadyNoLetter.PreparedReady σ p v z

end DynApproxIdx.Main.NativeGoodCompilerPreparedReady


