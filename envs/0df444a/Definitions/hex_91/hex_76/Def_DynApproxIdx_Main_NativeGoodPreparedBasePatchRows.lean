-- Prove2me | Definitions.hex_91.hex_76.Def_DynApproxIdx_Main_NativeGoodPreparedBasePatchRows
-- name    : DynApproxIdx_Main_NativeGoodPreparedBasePatchRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T00:07:19.051954+00:00
-- url     : https://prove2.me/theorems/917695d7-451d-56db-9e5e-92f496e7f553
-- title:
--   Base-level row bound for a prepared character edit
-- statement:
--   At parse level zero, the schedule preserves the raw insertion/deletion patch lengths, and the physical row lists that realize the patch have those same lengths. Therefore the old and new sides together contribute at most two rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_good_prepared_patch_schedule_bounds and the insertion/deletion patch definition.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds

namespace DynApproxIdx.Main.NativeGoodPreparedBasePatchRows
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeNumericFormation NativeReplacementTree OrderedNameTable
open FixedScaleController (PassRow)

/-- At base level, a one-character edit contributes at most one replacement row to each
side. This is the concrete per-operation premise needed by lifetime dictionary accounting. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : Table) (L : List ParseSymbol)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
      NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
    0 < H →
    ∀ oldRows newRows : ℕ → List NativeReplacementTree.Row,
      ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
        (dones : NativeNumericFormation.Pass → Finset ℕ)
        (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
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
          (oldRows 0).length + (newRows 0).length ≤ 2)

end DynApproxIdx.Main.NativeGoodPreparedBasePatchRows


