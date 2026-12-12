-- Prove2me | Definitions.hex_f3.hex_4c.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchProgramInput
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchProgramInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:32:39.446586+00:00
-- url     : https://prove2.me/theorems/f34cdf1b-ae37-51e5-9bc9-d4e22f9a44cf
-- title:
--   The executed prepared edit can feed the dual-fringe compiler at distinct windows
-- statement:
--   For a prepared one-letter edit with sufficient arena and scratch separation, this theorem executes the two pointer stores that select disjoint old/new windows. At the resulting state, any valid physical parse-level layout yields a complete input for the dual-fringe parse-repair compiler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_b4.hex_a0.Def_DynApproxIdx_Main_NativeGoodCanonicalInstalledWindow
import Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchProgramInput
open NativeGoodCanonicalInstalledWindow NativeGoodCanonicalEditStartPrepared
open NativeGoodCanonicalPreparedPatchInput NativeLetterIngress NativeStartEditDirectory
open NativeMeasuredSplice
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- From the concrete prepared edit, execute the distinct-window pointer installation and expose
the resulting compiler input whenever the physical level layout is established at that state. -/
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
      (∀ j, j ≠ DualPatchFringes.oldMiddle → j ≠ DualPatchFringes.newMiddle → d'.mem j = d.mem j) ∧
      ∀ (op : FragmentPass) (a : NativeMeasuredSplice.Arena) (D j H parseTop U : ℕ)
        (levelRow : PassRow) (x : OrderedNameTable.Table) (done : Finset ℕ)
        (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (before after : List ℕ),
        before = List.replicate e.oldLength (u.mem 56) →
        after = List.replicate e.newLength (u.mem 56) →
        NativeGoodCanonicalPreparedPatchInput.Layout op a D j H parseTop U levelRow x done dec name
          i bo bn before after (NativePatchRelay.spelling L') (fun _ => false) d' →
        DualPatchFringes.Input op a D j H parseTop U levelRow x done dec name
          i bo bn before after (NativePatchRelay.spelling L') (fun _ => false) d'

end DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchProgramInput


