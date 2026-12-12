-- Prove2me | Definitions.hex_d9.hex_34.Def_DynApproxIdx_Main_NativeGoodPreparedPatchPairCount
-- name    : DynApproxIdx_Main_NativeGoodPreparedPatchPairCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T19:47:41.969817+00:00
-- url     : https://prove2.me/theorems/d9340484-1d23-560d-b2a7-8f46cf917db7
-- title:
--   Cumulative old and new physical patch row bound over the parse hierarchy
-- statement:
--   If physical old-side and new-side rows at every parse level decode to their scheduled patches, their combined total over all active levels is bounded by the hierarchy height multiplied by the total initial edit-window length plus four times that height.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the accepted NativeGoodPreparedPatchScheduleBounds theorem, which provides the old and new replacement-window bounds at every parse level.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds

namespace DynApproxIdx.Main.NativeGoodPreparedPatchPairCount
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeNumericFormation NativeReplacementTree OrderedNameTable
open FixedScaleController (PassRow)

/-- Bound the combined old-side and new-side physical patch rows across all parse levels.
Each side realizes the corresponding scheduled replacement window. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : Table) (L : List ParseSymbol)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
    ∀ oldRows newRows : ℕ → List NativeReplacementTree.Row,
      ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
        (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
        (names : ℕ → ParseSymbol → ℕ),
        ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
          (NativeGoodPairedImage.state m) ∧
        ((∀ j, j < H →
          let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
          (oldRows j).map (fun r => decs j r.2) =
              (NativeParsePatchSchedule.patchAt ops
                (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
                initial j).old ∧
          (newRows j).map (fun r => decs j r.2) =
              (NativeParsePatchSchedule.patchAt ops
                (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
                initial j).new) →
          (∑ j ∈ Finset.range H, ((oldRows j).length + (newRows j).length)) ≤
            H * ((NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).old.length +
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).new.length + 4*H))

end DynApproxIdx.Main.NativeGoodPreparedPatchPairCount


