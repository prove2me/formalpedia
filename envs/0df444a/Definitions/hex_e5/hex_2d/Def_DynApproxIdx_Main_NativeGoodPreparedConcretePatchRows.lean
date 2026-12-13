-- Prove2me | Definitions.hex_e5.hex_2d.Def_DynApproxIdx_Main_NativeGoodPreparedConcretePatchRows
-- name    : DynApproxIdx_Main_NativeGoodPreparedConcretePatchRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:22:13.138667+00:00
-- url     : https://prove2.me/theorems/e52d62d1-2599-540b-bd9e-424b5f99bfa1
-- title:
--   Base and emitted rows form the prepared edit's concrete parse schedule
-- statement:
--   A base physical row pair that realizes the prepared edit, together with the emitted concrete row pairs from each aligned parse-level transition, gives physical row lists that decode to every level of the prepared patch schedule. Their summed size has the linear hierarchy bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule, good text image, and paired replacement publication invariants.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Definitions.hex_c2.hex_46.Def_DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary

namespace DynApproxIdx.Main.NativeGoodPreparedConcretePatchRows
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeGoodTextPatchSchedule NativeLetterIngress NativeStartEditDirectory
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open NativeConcretePublishedCommonVocabulary NativeConcretePlanPatchRows
open FixedScaleController (PassRow)

/-- A base row pair plus the emitted plans for later hierarchy levels form concrete row arrays
that realize the prepared edit's schedule at every level. -/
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
    ∀ (p : ℕ → NativeExecuteEditLayer.Plan) (Lbase : List ParseSymbol)
      (Lmid Lnew : ℕ → List ParseSymbol) (so sn wo wn root : ℕ → ℕ)
      (c z : ℕ → DynBrooks.Config w) (baseOld baseNew : List NativeReplacementTree.Row),
      decs 0 = NativeFaithfulExtend.vocDec Lbase →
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
      (∑ j ∈ Finset.range H,
        ((if j = 0 then baseOld else NativeConcretePlanPatchRows.oldRows (p (j-1))).length +
         (if j = 0 then baseNew else NativeConcretePlanPatchRows.newRows (p (j-1))).length)) ≤
        H * ((NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).old.length +
          (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).new.length + 4*H)

end DynApproxIdx.Main.NativeGoodPreparedConcretePatchRows


