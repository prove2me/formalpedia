-- Prove2me | Definitions.hex_6d.hex_7b.Def_DynApproxIdx_Main_NativeGoodPreparedConcretePatchRowArrays
-- name    : DynApproxIdx_Main_NativeGoodPreparedConcretePatchRowArrays
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:28:09.5669+00:00
-- url     : https://prove2.me/theorems/6d7b9015-7e52-52bf-bb98-460490c68790
-- title:
--   The good prepared image supplies concrete row arrays for its patch schedule
-- statement:
--   A good prepared edit supplies a sound no-letter parse image. Given concrete base rows and aligned emitted patch transitions, there are actual physical old and new row lists at every level whose decoded identifiers equal that level's scheduled patch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule and paired replacement publication invariants.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Definitions.hex_01.hex_69.Def_DynApproxIdx_Main_NativeScheduledConcreteRowArrays

namespace DynApproxIdx.Main.NativeGoodPreparedConcretePatchRowArrays
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeGoodTextPatchSchedule NativeLetterIngress NativeStartEditDirectory
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open NativeScheduledConcreteRowArrays FixedScaleController

/-- A good prepared edit yields its semantic no-letter hierarchy and, given concrete base rows
and aligned emitted transitions, actual physical row arrays realizing every scheduled patch. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
    ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
        (NativeGoodPairedImage.state m) ∧
    ∀ (p : ℕ → NativeExecuteEditLayer.Plan) (Lmid Lnew : ℕ → List ParseSymbol)
      (so sn wo wn root : ℕ → ℕ) (c z : ℕ → DynBrooks.Config w)
      (baseOld baseNew : List NativeReplacementTree.Row),
      (∀ j, j+1 < H → decs (j+1) = NativeFaithfulExtend.vocDec (Lnew j)) →
      baseOld.map (fun r => decs 0 r.2) =
        (NativeParsePatchSchedule.patchAt ops
          (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
          (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) 0).old →
      baseNew.map (fun r => decs 0 r.2) =
        (NativeParsePatchSchedule.patchAt ops
          (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
          (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) 0).new →
      (∀ j, j+1 < H →
        (p j).op = ops j ∧
        NativeEditLayerMeaning.asMeasured (p j) (p j).current.original =
          (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names) j ∧
        NativeEditLayerMeaning.Aligned (p j)
          (NativeParsePatchSchedule.patchAt ops
            (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
            (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j) ∧
        NativeExecuteEditLayer.Emitted (p j)
          ((p j).relay (so j) (sn j) (Lmid j) (Lnew j))
          (wo j) (wn j) (root j) (c j) (z j)) →
      ∃ oldRows newRows : ℕ → List NativeReplacementTree.Row,
        ∀ j, j < H →
          (oldRows j).map (fun r => decs j r.2) =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).old ∧
          (newRows j).map (fun r => decs j r.2) =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new

end DynApproxIdx.Main.NativeGoodPreparedConcretePatchRowArrays


