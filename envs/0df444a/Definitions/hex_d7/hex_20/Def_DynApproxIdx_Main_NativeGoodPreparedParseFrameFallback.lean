-- Prove2me | Definitions.hex_d7.hex_20.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameFallback
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseFrameFallback
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:55:18.401281+00:00
-- url     : https://prove2.me/theorems/d720dad4-a9d0-5fcf-8510-56d94a1de862
-- title:
--   The live fallback witness supplies the inverse-plane separation bound
-- statement:
--   For a nonempty standard parse image, suppose the fallback source cursor begins above the standard companion plane and the fallback allocation is at least one unit larger than the parse arena. Then a prepared edit preserves the parse image; the fallback live invariant supplies the required inverse-plane separation automatically.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_67.hex_8f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication
import Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage

namespace DynApproxIdx.Main.NativeGoodPreparedParseFrameFallback
open NativeGoodPreparedParseFrameStandardApplication
open NativeGoodCanonicalTextImage NativeParseLevelsNoLetter NativeNumericFormation
open NativeLetterIngress NativeStartEditDirectory NativeMeasuredSplice
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Specialize the standard-arena frame application to the actual fallback witness. Its live
invariant supplies the inverse-plane bound automatically; only the source-cursor separation
remains an explicit layout fact. -/
def Spec : Prop :=
  ∀ {w : ℕ} (sc M X E N C : ℕ) (ts : List ℕ) (m : ℕ → BitVec w)
    (fw : FallbackWitness sc M X E N C ts m)
    (R jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (D parseTop : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d0 d : NatState)
    (high : ∀ mo, DirectoryParseRepair.highReady
      (DirectoryParseRepair.minSource D H) (dones mo))
    (i : ℕ) (t : OrderedNameTable.Table) (L L' : List ParseSymbol)
    (e : Edit) (T : List ℕ) (words : ℕ),
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names s →
    0 < H →
    NativeStartEditDirectory.Prepared R fw.B fw.top (NativeEnterRejectedMode.width fw.U)
      (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.middle fw.U)
      (NativeEnterRejectedMode.descriptor fw.U) fw.inv i t L e T s d0 d words L' →
    arenas = NativeParseLevelsInit.arenas R fw.B jobs U H →
    160 ≤ U → 66 * U + 32 ≤ fw.top → U + 1 ≤ fw.U →
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodPreparedParseFrameFallback


