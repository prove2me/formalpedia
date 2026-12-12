-- Prove2me | Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
-- name    : DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T09:04:05.664844+00:00
-- url     : https://prove2.me/theorems/c59621ab-50c8-5e46-8d74-f11ad64c1037
-- title:
--   Bound the real edit windows at every parse level
-- statement:
--   For a prepared edit and a sound semantic parse image, the ingress patch propagates through all old parse trees. At level $j$, the resulting patch connects the old and edited represented texts, and each patch boundary has grown by at most $2j$ symbols.
-- source:
--   Dynamic Approximate Text Indexing, multi-level parsing and local edit propagation.

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Definitions.hex_b4.hex_f6.Def_DynApproxIdx_Main_NativeGoodTextPatchSchedule

namespace DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds
open NativeGoodTextImage NativeGoodPairedImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeGoodTextPatchSchedule
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable LocalParseSplice
open FixedScaleController (PassRow)

/-- The good-mode ingress produces the level-zero patch. Propagation gives both
correctness and a linear bound on every level's replacement window. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (L : List ParseSymbol) (e : NativeLetterIngress.Edit)
      (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
      (prepared : NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L') →
      ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
        (dones : NativeNumericFormation.Pass → Finset ℕ)
        (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
        ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
          (NativeGoodPairedImage.state m) ∧
        (∀ j, j < H → NativeEditFringes.sequence (decs j)
          (DualPatchFringes.form (xs j)) = levelText ops (ts.map ParseSymbol.letter) j) ∧
        ∀ j, j ≤ H →
          let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
          LocalParseSplice.applies
            (NativeParsePatchSchedule.patchAt ops
              (measuredAt ops D H parseTop U rows xs decs names) initial j)
            (levelText ops (ts.map ParseSymbol.letter) j)
            (levelText ops (((e.operation i).apply ts).map ParseSymbol.letter) j) ∧
          (NativeParsePatchSchedule.patchAt ops
            (measuredAt ops D H parseTop U rows xs decs names) initial j).old.length ≤
              initial.old.length + 2*j ∧
          (NativeParsePatchSchedule.patchAt ops
            (measuredAt ops D H parseTop U rows xs decs names) initial j).new.length ≤
              initial.new.length + 2*j

end DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds


