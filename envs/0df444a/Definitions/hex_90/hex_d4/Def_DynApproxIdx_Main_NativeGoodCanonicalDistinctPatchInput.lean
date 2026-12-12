-- Prove2me | Definitions.hex_90.hex_d4.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctPatchInput
-- name    : DynApproxIdx_Main_NativeGoodCanonicalDistinctPatchInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:17:26.448299+00:00
-- url     : https://prove2.me/theorems/90d46305-3bb0-5e86-858a-3626a77c8169
-- title:
--   The relocated canonical edit windows complete the parse compiler input
-- statement:
--   Given a prepared one-letter edit, a canonical parse-name correspondence, and a valid physical parse-level layout at the safely separated old and new window addresses, this theorem constructs the complete input record for the dual-fringe parse-repair compiler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_6f.hex_96.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctWindow
import Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput

namespace DynApproxIdx.Main.NativeGoodCanonicalDistinctPatchInput
open NativeGoodCanonicalDistinctWindow NativeGoodCanonicalEditStartPrepared
open NativeGoodCanonicalPreparedPatchInput NativeLetterIngress NativeStartEditDirectory
open NativePatchRelay NativeNumericFormation DualPatchFringes NativeMeasuredSplice
open NativeEditFringes OrderedNameTable DirectoryParseRepair FixedScaleController
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Combining the relocated empty window with a physical level layout completes the dual-fringe
input consumed by the existing parse-edit compiler. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : Edit) (i mid parseU R B top wb row rb : ℕ)
    (t : OrderedNameTable.Table) (T : List ℕ)
    (s u d : NatState) (words : ℕ) (L' : List ParseSymbol),
    131 ≤ mid → mid + 13 < R → DualPatchFringes.scratch parseU + 67 ≤ mid - 3 →
    e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
    NativeStartEditDirectory.Prepared R B top wb mid mid row rb i t L e T s u d words L' →
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i mid mid u d L' →
    ∀ (op : FragmentPass) (a : NativeMeasuredSplice.Arena) (D j H parseTop U : ℕ)
      (levelRow : PassRow) (x : OrderedNameTable.Table) (done : Finset ℕ)
      (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
      (before after : List ℕ),
      before = List.replicate e.oldLength (u.mem 56) →
      after = List.replicate e.newLength (u.mem 56) →
      (∀ bo bn, (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) →
        NativeGoodCanonicalPreparedPatchInput.Layout op a D j H parseTop U levelRow x done dec name
          i bo bn before after (spelling L') (fun _ => false) d) →
      ∃ bo bn,
        (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) ∧
        DualPatchFringes.Input op a D j H parseTop U levelRow x done dec name
          i bo bn before after (spelling L') (fun _ => false) d

end DynApproxIdx.Main.NativeGoodCanonicalDistinctPatchInput


