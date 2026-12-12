-- Prove2me | Definitions.hex_38.hex_30.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrame
-- name    : DynApproxIdx_Main_NativeGoodParseImageIngressFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:35:39.661611+00:00
-- url     : https://prove2.me/theorems/3830288d-e544-5e60-ba7c-f8c17186eb05
-- title:
--   The parse image survives the fixed good-edit ingress prefix
-- statement:
--   The good-edit ingress prefix raises a temporary flag and writes four scalar setup registers. Each of these cells lies below 160. If the persistent parse directory and companion planes begin at or above 160, the prefix preserves every parse-image memory cell and therefore preserves the full non-letter parse invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_b7.hex_a1.Def_DynApproxIdx_Main_NativeGoodEditIngressProgram
import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame

namespace DynApproxIdx.Main.NativeGoodParseImageIngressFrame
open NativeGoodEditIngressProgram NativeParseLevelsNoLetterFrame NativeParseLevelsNoLetter
open NativeParseLevels NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open NativeRejectedHardQuery (flagCell)
open RangeTree.RAM

/-- The five scalar stores that prepare good-edit ingress stay below the parse image's
directory and companion planes, so an initialized parse image survives this prefix. -/
def Spec : Prop :=
  ∀ (R U inv : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    160 ≤ U →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    BEval R (NativeGoodEditIngressProgram.program U inv) s 5 d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodParseImageIngressFrame


