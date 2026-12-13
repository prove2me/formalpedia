-- Prove2me | Definitions.hex_ff.hex_ba.Def_DynApproxIdx_Main_NativeGoodPreparedIngressConcretePatchRows
-- name    : DynApproxIdx_Main_NativeGoodPreparedIngressConcretePatchRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:36:24.260034+00:00
-- url     : https://prove2.me/theorems/ffba72df-8d3d-5369-9e1b-1aba57945d90
-- title:
--   Ingress constructs the base physical rows for the prepared patch schedule
-- statement:
--   The start-edit ingress identifies the edited letter and its numeric identifier. If the level-zero decoder maps that identifier to the letter, replicating its row zero or one time gives the concrete base old/new patch rows; preceding emitted transitions then construct the higher-level row arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing letter ingress, parse-patch schedule, and paired replacement publication invariants.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Definitions.hex_01.hex_69.Def_DynApproxIdx_Main_NativeScheduledConcreteRowArrays
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeGoodPreparedIngressConcretePatchRows
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeGoodTextPatchSchedule NativeLetterIngress NativeStartEditDirectory
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open NativeScheduledConcreteRowArrays FixedScaleController

/-- The start-edit ingress's single named letter supplies the actual base rows: each side is a
zero-or-one row list carrying the same symbol ID. Earlier emitted plans then fill higher levels. -/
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
      (so sn wo wn root : ℕ → ℕ) (c z : ℕ → DynBrooks.Config w),
      decs 0 (u.mem 56) = ParseSymbol.letter (NativeLetterIngress.editLetter e ts i) →
      (∀ j, j+1 < H → decs (j+1) = NativeFaithfulExtend.vocDec (Lnew j)) →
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

end DynApproxIdx.Main.NativeGoodPreparedIngressConcretePatchRows


