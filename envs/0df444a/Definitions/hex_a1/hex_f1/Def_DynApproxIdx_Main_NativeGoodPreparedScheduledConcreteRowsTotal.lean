-- Prove2me | Definitions.hex_a1.hex_f1.Def_DynApproxIdx_Main_NativeGoodPreparedScheduledConcreteRowsTotal
-- name    : DynApproxIdx_Main_NativeGoodPreparedScheduledConcreteRowsTotal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:14:44.596887+00:00
-- url     : https://prove2.me/theorems/a1f15bff-6850-5688-b0ed-9f93d7dba971
-- title:
--   Concrete paired rows fit the prepared edit's linear schedule budget
-- statement:
--   For a prepared one-character edit in the good text image, any family of aligned and emitted parse-level plans has at most $H$ times the raw edit size plus the hierarchy allowance concrete physical old and new rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule, good text image, and paired replacement publication invariants.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Definitions.hex_64.hex_1e.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsTotal

namespace DynApproxIdx.Main.NativeGoodPreparedScheduledConcreteRowsTotal
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeGoodTextPatchSchedule NativeLetterIngress NativeStartEditDirectory
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open FixedScaleController (PassRow)

/-- In the good prepared-edit image, an aligned and emitted family of level plans has a total
concrete paired-row count bounded directly by the original edit size and hierarchy height. -/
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
    ∀ (p : ℕ → NativeExecuteEditLayer.Plan)
      (so sn wo wn root : ℕ → ℕ) (Lmid Lnew : ℕ → List ParseSymbol)
      (c z : ℕ → DynBrooks.Config w),
      (∀ j, j < H → (p j).op = ops j) →
      (∀ j, j < H → NativeEditLayerMeaning.asMeasured (p j) (p j).current.original =
        (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names) j) →
      (∀ j, j < H → NativeEditLayerMeaning.Aligned (p j)
        (NativeParsePatchSchedule.patchAt ops
          (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
          (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j)) →
      (∀ j, j < H → NativeExecuteEditLayer.Emitted (p j)
        ((p j).relay (so j) (sn j) (Lmid j) (Lnew j)) (wo j) (wn j) (root j) (c j) (z j)) →
      (∑ j ∈ Finset.range H,
        ((NativeConcretePlanPatchRows.oldRows (p j)).length +
          (NativeConcretePlanPatchRows.newRows (p j)).length)) ≤
        H * ((NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).old.length +
          (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).new.length + 4*H)

end DynApproxIdx.Main.NativeGoodPreparedScheduledConcreteRowsTotal


