-- Prove2me | Definitions.hex_13.hex_93.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchTransition
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchTransition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:48:56.993902+00:00
-- url     : https://prove2.me/theorems/13939570-c70f-587a-a690-f89b31e06821
-- title:
--   One prepared edit installs and executes the level-zero parse repair
-- statement:
--   For a prepared one-letter edit with sufficient arena and scratch separation, this theorem installs the distinct old/new window pointers and then executes the fixed-scale dual-fringe repair program. Its sole remaining input is a valid physical parse-level layout at the post-installation state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_f3.hex_4c.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchProgramInput
import Definitions.hex_1e.hex_14.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchExecution

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchTransition
open NativeGoodCanonicalPreparedPatchProgramInput NativeGoodCanonicalPreparedPatchExecution
open NativeGoodCanonicalEditStartPrepared NativeGoodCanonicalPreparedPatchInput
open NativeLetterIngress NativeStartEditDirectory NativeMeasuredSplice
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Compose preparation, distinct pointer installation, and bounded fringe execution into one
level-zero transition, leaving only the state-dependent physical layout as an explicit input. -/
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
        a.R = R →
        before = List.replicate e.oldLength (u.mem 56) →
        after = List.replicate e.newLength (u.mem 56) →
        NativeGoodCanonicalPreparedPatchInput.Layout op a D j H parseTop U levelRow x done dec name
          i bo bn before after (NativePatchRelay.spelling L') (fun _ => false) d' →
        ∃ k d'',
          k ≤ 96 * (NativeEditFringes.levels (DualPatchFringes.form x) + 1) + 82 ∧
          BEval R (DualPatchFringes.program (NativeParseInfo.kind op)) d' k d'' ∧
          DualPatchFringes.Output op U i bo bn x dec name before after
            (NativePatchRelay.spelling L') (fun _ => false) d' d''

end DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchTransition


