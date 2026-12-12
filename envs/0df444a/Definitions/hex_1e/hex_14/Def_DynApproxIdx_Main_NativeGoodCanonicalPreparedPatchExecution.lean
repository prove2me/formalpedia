-- Prove2me | Definitions.hex_1e.hex_14.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchExecution
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchExecution
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:40:16.771963+00:00
-- url     : https://prove2.me/theorems/1e140ee2-cc90-5e0f-871e-3202dd3c182d
-- title:
--   The installed canonical windows execute the bounded dual-fringe repair
-- statement:
--   After the two pointer stores select the canonical old/new windows, a valid physical parse-level layout supplies the dual-fringe input. The theorem runs the fixed-scale repair program, returns its measured output, and preserves the program's explicit word-RAM cost bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput
import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall
import Theorems.hex_c4.hex_62.Thm_DynApproxIdx_Main_native_fixed_scale_dual_fringe_buffers

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchExecution
open NativeGoodCanonicalEditStartPrepared NativeGoodCanonicalPreparedPatchInput
open NativeGoodDistinctPointerInstall NativePatchRelay NativeNumericFormation NativeEditFringes
open DualPatchFringes NativeMeasuredSplice
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- After the pointer stores select two canonical, disjoint windows, a valid physical parse-level
layout yields a bounded execution of the dual-fringe repair program and its measured output. -/
def Spec : Prop :=
  ∀ (R : ℕ) (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : NativeLetterIngress.Edit)
    (i bo bn : ℕ) (u d d' : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d' L' →
    BEval R (NativeGoodDistinctPointerInstall.program bo bn) d 2 d' →
    d'.mem oldMiddle = bo → d'.mem newMiddle = bn →
    ∀ (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow)
      (x : OrderedNameTable.Table) (done : Finset ℕ)
      (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) (before after : List ℕ),
      a.R = R →
      before = List.replicate e.oldLength (u.mem 56) →
      after = List.replicate e.newLength (u.mem 56) →
      Layout op a D j H top U row x done dec name i bo bn before after
        (NativePatchRelay.spelling L') (fun _ => false) d' →
      ∃ k d'',
        k ≤ 96 * (NativeEditFringes.levels (form x) + 1) + 82 ∧
        BEval R (DualPatchFringes.program (NativeParseInfo.kind op)) d' k d'' ∧
        Output op U i bo bn x dec name before after
          (NativePatchRelay.spelling L') (fun _ => false) d' d''

end DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchExecution


