-- Prove2me | Definitions.hex_08.hex_e0.Def_DynApproxIdx_Main_NativeGoodDistinctPatchWindows
-- name    : DynApproxIdx_Main_NativeGoodDistinctPatchWindows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:05:55.428405+00:00
-- url     : https://prove2.me/theorems/08e09cb1-87cf-5fe9-9e75-2eb0fa3d091a
-- title:
--   The empty side of a one-letter edit can use a separate patch window
-- statement:
--   For a prepared one-letter insertion or deletion, one side of the edit is empty and the other side is the prepared three-word row. The theorem assigns the empty side a nearby, disjoint address and proves both patch bands, scratch separation, and stored word arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeGoodDistinctPatchWindows
open NativeLetterIngress NativeStartEditDirectory NativePatchRelay NativeNumericFormation
open DualPatchFringes NativeMeasuredSplice NativeRunBoundaries

/-- When a letter edit has one empty side and one three-word side, the prepared middle row can
serve as the nonempty window while a nearby disjoint address represents the empty window. -/
def Spec : Prop :=
  ∀ (R B top wb mid row rb i parseU : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
    131 ≤ mid → mid + 13 < R →
    DualPatchFringes.scratch parseU + 67 ≤ mid - 3 →
    e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
    NativeStartEditDirectory.Prepared R B top wb mid mid row rb i t L e T s u d words L' →
    ∃ bo bn,
      (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) ∧
      Band R bo (before e (u.mem 56)) ∧ Band R bn (after e (u.mem 56)) ∧
      DualPatchFringes.scratch parseU + 67 ≤ bo - 3 ∧
      DualPatchFringes.scratch parseU + 67 ≤ bn - 3 ∧
      wordsAt d.mem bo (source (spelling L') (fun _ => false) (before e (u.mem 56))) ∧
      wordsAt d.mem bn (source (spelling L') (fun _ => false) (after e (u.mem 56))) ∧
      (∀ z, active bo (before e (u.mem 56)).length z →
        ¬ active bn (after e (u.mem 56)).length z)

end DynApproxIdx.Main.NativeGoodDistinctPatchWindows


