-- Prove2me | Definitions.hex_0e.hex_b1.Def_DynApproxIdx_Main_NativeGoodPreparedPatchRowCountTotal
-- name    : DynApproxIdx_Main_NativeGoodPreparedPatchRowCountTotal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T19:43:00.142391+00:00
-- url     : https://prove2.me/theorems/0eb10e42-bd54-587c-8c94-94c59eb865ba
-- title:
--   Cumulative physical replacement-row bound over the parse hierarchy
-- statement:
--   If at every parse level the physical replacement rows decode to the semantic scheduled patch, then their total number over all active levels is at most the hierarchy height multiplied by the initial replacement length plus twice the height.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the accepted NativeGoodPreparedPatchRowCount theorem, which transfers the prepared edit schedule's per-level window bound to physical compiler rows.

import Definitions.hex_83.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedPatchRowCount

namespace DynApproxIdx.Main.NativeGoodPreparedPatchRowCountTotal
open NativeGoodPreparedPatchRowCount NativeGoodTextImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeNumericFormation NativeReplacementTree OrderedNameTable
open FixedScaleController (PassRow)

/-- Sum the physical replacement-row counts over the parse hierarchy. Once each row list
realizes its scheduled patch, the levelwise growth bound gives a quadratic-in-height total. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : Table) (L : List ParseSymbol)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
    ∀ rs : ℕ → List NativeReplacementTree.Row,
      ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
        (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
        (names : ℕ → ParseSymbol → ℕ),
        ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
          (NativeGoodPairedImage.state m) ∧
        ((∀ j, j < H →
          let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
          (rs j).map (fun r => decs j r.2) =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              initial j).new) →
          (∑ j ∈ Finset.range H, (rs j).length) ≤
            H * ((NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).new.length + 2*H))

end DynApproxIdx.Main.NativeGoodPreparedPatchRowCountTotal


