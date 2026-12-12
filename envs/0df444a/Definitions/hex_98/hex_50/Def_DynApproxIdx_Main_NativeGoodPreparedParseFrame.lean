-- Prove2me | Definitions.hex_98.hex_50.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrame
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:38:09.841299+00:00
-- url     : https://prove2.me/theorems/9850ef32-fea5-557b-9aab-80b23b36e7dc
-- title:
--   Prepared edit ingress preserves a disjoint parse image
-- statement:
--   Let a stored parse image occupy its directory interval and arena companion cells. If a prepared letter edit leaves those cells outside its scalar, dictionary, source, middle-buffer, retained-row, and control writes, then the parse image remains valid after edit start.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame

namespace DynApproxIdx.Main.NativeGoodPreparedParseFrame
open NativeGoodCanonicalEditStartPrepared NativeParseLevelsNoLetter
open NativeParseLevels (arenaAt)
open NativeLetterIngress NativeStartEditDirectory NativeMeasuredSplice
open NativeNumericFormation (Pass)
open MeasuredSpliceCompanion (base)
open DirectoryParseRepair (highReady minSource)
open RangeTree.RAM

/-- The edit-start allocations stay away from every memory cell used by a parse image. -/
def Safe (R B top wb bo bn row rb i : ℕ) (e : Edit) (words : ℕ)
    (D parseTop : ℕ) (arenas : ℕ → Arena) (H : ℕ) (d : NatState) : Prop :=
  ∀ j,
    (D ≤ j ∧ j < parseTop ∨
      ∃ l, l < H ∧ ∃ q, q < (arenas l).limit ∧ ∃ k, k < 32 ∧
        j = base (arenas l).C q + k) →
    128 ≤ j ∧
    j ≠ 136 ∧ j ≠ 137 ∧ j ≠ 138 ∧
    j ≠ wb + d.mem 56 ∧ j ≠ rb + d.mem 56 ∧
    (j < top ∨ top + words ≤ j) ∧
    (j < middle e bo bn ∨ middle e bo bn + 3 ≤ j) ∧
    (j < row ∨ row + 6 ≤ j) ∧
    j ∉ NativeStartEditDirectory.writes

/-- If the prepared ingress allocations avoid the parse directory and arena cells, the
stored parse image survives the edit-start program. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H parseTop U : ℕ)
    (rows : ℕ → FixedScaleController.PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (imageState ingressState finalState : NatState)
    (high : ∀ mo, highReady (minSource D H) (dones mo))
    (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ) (words : ℕ) (L' : List ParseSymbol),
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names imageState →
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T
      imageState ingressState finalState words L' →
    Safe R B top wb bo bn row rb i e words D parseTop
      (fun l => arenaAt ops arenas l) H ingressState →
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names finalState

end DynApproxIdx.Main.NativeGoodPreparedParseFrame


