-- Prove2me | Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall
-- name    : DynApproxIdx_Main_NativeGoodDistinctPointerInstall
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:26:58.618673+00:00
-- url     : https://prove2.me/theorems/8707e0f6-11ba-5955-94d3-833c785814de
-- title:
--   The compiler control cells can be switched to disjoint canonical windows
-- statement:
--   When the old and new canonical replacement words are stored in disjoint windows above the control area, two word-RAM stores point the dual-fringe compiler at those windows. The operation preserves the canonical text decomposition and both stored word arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeGoodDistinctPointerInstall
open NativeGoodCanonicalEditStartPrepared NativeLetterIngress NativePatchRelay
open NativeNumericFormation DualPatchFringes NativeStartEditDirectory
open RangeTree.RAM

def program (bo bn : ℕ) : Cmd :=
  Cmd.seq (.store (.lit DualPatchFringes.oldMiddle) (.lit bo))
    (.store (.lit DualPatchFringes.newMiddle) (.lit bn))

/-- Install the relocated patch-window pointers after prepared words are present. The two stores
leave the canonical semantic window facts valid because the actual word arrays are above the
control cells. -/
def Spec : Prop :=
  ∀ (R : ℕ) (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : Edit) (i bo bn : ℕ)
    (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d L' →
    160 ≤ bo - 3 → 160 ≤ bn - 3 → bo < R → bn < R →
    ∃ d', BEval R (program bo bn) d 2 d' ∧
      d'.mem DualPatchFringes.oldMiddle = bo ∧ d'.mem DualPatchFringes.newMiddle = bn ∧
      NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d' L' ∧
      (∀ j, j ≠ DualPatchFringes.oldMiddle → j ≠ DualPatchFringes.newMiddle → d'.mem j = d.mem j)

end DynApproxIdx.Main.NativeGoodDistinctPointerInstall


