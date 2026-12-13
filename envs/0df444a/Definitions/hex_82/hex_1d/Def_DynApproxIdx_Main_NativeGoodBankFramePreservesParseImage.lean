-- Prove2me | Definitions.hex_82.hex_1d.Def_DynApproxIdx_Main_NativeGoodBankFramePreservesParseImage
-- name    : DynApproxIdx_Main_NativeGoodBankFramePreservesParseImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:48:31.58907+00:00
-- url     : https://prove2.me/theorems/821d2c49-b090-5123-b1c9-5846c50a7848
-- title:
--   Parse images survive bank selection
-- statement:
--   A no-letter parse image survives first the stable scan that leaves all addresses from 128 upward unchanged, then the bank-selection frame, which only changes two low control cells and agrees elsewhere outside the register region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and bank-selection frame.

import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeGoodBankFramePreservesParseImage
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsNoLetterFrame
open NativeParseLevelsInit NativeExecuteEditLayer NativeNumericFormation
open NativeMeasuredSplice OrderedNameTable MeasuredSpliceCompanion RangeTree.RAM

/-- The directory and companion cells that define a parse image lie above address 128.
Consequently the image survives both the stable scan and the low-cell bank-selection frame. -/
def Spec : Prop :=
  ∀ {w : ℕ} (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (c d v : Config w) (p : Plan)
    (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ U →
    (∀ k, 128 ≤ k → d.mem k = c.mem k) →
    NativeExecuteEditLayer.BankFrame p d v →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe v)

end DynApproxIdx.Main.NativeGoodBankFramePreservesParseImage


