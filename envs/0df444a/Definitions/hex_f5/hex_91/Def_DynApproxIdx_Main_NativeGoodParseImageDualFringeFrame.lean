-- Prove2me | Definitions.hex_f5.hex_91.Def_DynApproxIdx_Main_NativeGoodParseImageDualFringeFrame
-- name    : DynApproxIdx_Main_NativeGoodParseImageDualFringeFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T18:53:02.255649+00:00
-- url     : https://prove2.me/theorems/f591b274-4182-5214-8ef4-074413ae80d4
-- title:
--   Persistent parse-image framing across the dual-fringe repair
-- statement:
--   For standard alternating run/pair arenas, a dual-fringe repair preserves the stored parse image whenever its windows start beyond the scratch region. The repair may change its private scratch and patch-window cells, while the directory and measured companion records remain intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 3 and Appendix B. This is a physical memory-frame lemma for the parse representation used by the fixed-scale implementation.

import Definitions.hex_40.hex_0a.Def_DynApproxIdx_Main_NativeGoodParseImageMemoryFrame
import Definitions.hex_34.hex_07.Def_DynApproxIdx_Main_NativeStandardCompanionsBelowEditScratch
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeGoodParseImageDualFringeFrame
open NativeGoodParseImageMemoryFrame NativeParseLevelsNoLetter NativeParseLevels
open NativeParseLevelsInit NativeNumericFormation NativeMeasuredSplice
open NativeStandardCompanionsBelowEditScratch MeasuredSpliceCompanion DirectoryParseRepair
open DualPatchFringes
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- A standard dual-fringe repair changes only scratch and patch-window cells, so it preserves
the persistent parse directory and all measured companion records. -/
def Spec : Prop :=
  ∀ (R B jobs : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    arenas = NativeParseLevelsInit.arenas R B jobs U H → 160 ≤ U → top ≤ U →
    ∀ (op : FragmentPass) (i bo bn : ℕ) (x : OrderedNameTable.Table)
      (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
      (before after : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool),
      scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
      Output op U i bo bn x dec name before after width side s d →
      ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodParseImageDualFringeFrame


