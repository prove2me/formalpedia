-- Prove2me | Definitions.hex_b4.hex_a0.Def_DynApproxIdx_Main_NativeGoodCanonicalInstalledWindow
-- name    : DynApproxIdx_Main_NativeGoodCanonicalInstalledWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:29:14.292963+00:00
-- url     : https://prove2.me/theorems/b4a06a96-7f49-5337-8f53-d89640d182e1
-- title:
--   The prepared edit state can be switched to its canonical distinct windows
-- statement:
--   Starting from the ordinary prepared edit state, with one empty replacement side and sufficient arena/scratch separation, this theorem selects a nearby disjoint address for the empty side, executes the two control-pointer stores, and preserves both the old/new semantic context and the stored replacement arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_6f.hex_96.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctWindow
import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall

namespace DynApproxIdx.Main.NativeGoodCanonicalInstalledWindow
open NativeGoodCanonicalDistinctWindow NativeGoodDistinctPointerInstall
open NativeGoodCanonicalEditStartPrepared NativeStartEditDirectory
open NativeLetterIngress NativeMeasuredSplice
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Produce the post-preparation state with both canonical patch windows selected in the compiler
control cells, including preservation of the semantic window certificate. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : Edit) (i mid parseU R B top wb row rb : ℕ)
    (t : OrderedNameTable.Table) (T : List ℕ)
    (s u d : NatState) (words : ℕ) (L' : List ParseSymbol),
    160 ≤ parseU → 131 ≤ mid → mid + 13 < R →
    DualPatchFringes.scratch parseU + 67 ≤ mid - 3 →
    e.oldLength + e.newLength = 1 → (e.oldLength = 0 ∨ e.newLength = 0) →
    NativeStartEditDirectory.Prepared R B top wb mid mid row rb i t L e T s u d words L' →
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i mid mid u d L' →
    ∃ bo bn d',
      (bo = mid ∧ bn = mid + 10 ∨ bo = mid + 10 ∧ bn = mid) ∧
      BEval R (NativeGoodDistinctPointerInstall.program bo bn) d 2 d' ∧
      d'.mem DualPatchFringes.oldMiddle = bo ∧ d'.mem DualPatchFringes.newMiddle = bn ∧
      NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d' L' ∧
      (∀ j, j ≠ DualPatchFringes.oldMiddle → j ≠ DualPatchFringes.newMiddle → d'.mem j = d.mem j)

end DynApproxIdx.Main.NativeGoodCanonicalInstalledWindow


