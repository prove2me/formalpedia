-- Prove2me | Definitions.hex_83.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedPatchRowCount
-- name    : DynApproxIdx_Main_NativeGoodPreparedPatchRowCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T19:33:24.83003+00:00
-- url     : https://prove2.me/theorems/83ca1c99-269c-5ca9-bb87-6ec344579e4c
-- title:
--   Linear physical replacement-row counts from the semantic edit schedule
-- statement:
--   For every maintained good parse image and prepared edit, a physical list of replacement rows whose decoded IDs realize the scheduled patch at level j has length at most the initial replacement length plus 2j.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the formal levelwise edit-window bound in the accepted NativeGoodPreparedPatchScheduleBounds theorem; this is the direct list-length consequence required when accounting for physical compiler replacement rows.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds

namespace DynApproxIdx.Main.NativeGoodPreparedPatchRowCount
open NativeGoodPreparedPatchScheduleBounds NativeGoodTextImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeNumericFormation NativeReplacementTree OrderedNameTable
open FixedScaleController (PassRow)

/-- A physical replacement-row list that realizes the semantic patch at level `j` has
the same length as that patch. The propagated schedule therefore gives the compiler's
replacement-row count a linear bound in the level. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : Table) (L : List ParseSymbol)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
    ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
        (NativeGoodPairedImage.state m) ∧
      ∀ j, j < H →
        let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
        ∀ rs : List NativeReplacementTree.Row,
          rs.map (fun r => decs j r.2) =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              initial j).new →
          rs.length ≤ initial.new.length + 2*j

end DynApproxIdx.Main.NativeGoodPreparedPatchRowCount


