-- Prove2me | Definitions.hex_6f.hex_96.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctWindow
-- name    : DynApproxIdx_Main_NativeGoodCanonicalDistinctWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:10:36.327943+00:00
-- url     : https://prove2.me/theorems/6f9644e0-a28d-5dbe-8dec-a06f0b6e75fe
-- title:
--   The canonical semantic edit window can use distinct physical buffers
-- statement:
--   A prepared insertion or deletion has one empty side and one nonempty single-letter side. Assuming safe arena and parser-scratch bounds, the theorem moves the empty physical window to a nearby disjoint address and retains the semantic common context and canonical name correspondence for the old and new parse strings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_08.hex_e0.Def_DynApproxIdx_Main_NativeGoodDistinctPatchWindows

namespace DynApproxIdx.Main.NativeGoodCanonicalDistinctWindow
open NativeGoodCanonicalEditStartPrepared NativeGoodDistinctPatchWindows
open NativeLetterIngress NativeStartEditDirectory NativePatchRelay NativeNumericFormation
open DualPatchFringes NativeMeasuredSplice NativeEditFringes
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Move the empty half of a canonical prepared edit away from the nonempty half while preserving
the semantic common context and the canonical vocabulary correspondence. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : Edit) (i mid parseU R B top wb row rb : ℕ)
    (t : OrderedNameTable.Table) (T : List ℕ)
    (s u d : NatState) (words : ℕ) (L' : List ParseSymbol),
    131 ≤ mid → mid + 13 < R → DualPatchFringes.scratch parseU + 67 ≤ mid - 3 →
    e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
    NativeStartEditDirectory.Prepared R B top wb mid mid row rb i t L e T s u d words L' →
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i mid mid u d L' →
    ∃ bo bn,
      (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) ∧
      NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d L'

end DynApproxIdx.Main.NativeGoodCanonicalDistinctWindow


