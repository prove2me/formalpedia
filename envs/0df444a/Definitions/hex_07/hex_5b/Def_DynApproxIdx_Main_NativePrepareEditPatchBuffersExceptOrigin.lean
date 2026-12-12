-- Prove2me | Definitions.hex_07.hex_5b.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffersExceptOrigin
-- name    : DynApproxIdx_Main_NativePrepareEditPatchBuffersExceptOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T05:40:34.991571+00:00
-- url     : https://prove2.me/theorems/075b9d3a-adf5-5041-af6f-d8e614ae50d7
-- title:
--   Preparing parse fringe buffers with a saved-origin frame exception
-- statement:
--   For a valid selected parse level and its two physical text windows, the fringe preparation routine runs within its linear-in-level count budget. It records both serialized fringe buffers and the selected origin. Its memory frame holds at all promised kept cells except the saved-origin cell, which the routine explicitly writes.
-- source:
--   Concrete adapter composing the measured dual-fringe constructor with the serialized-window origin save.

import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers

namespace DynApproxIdx.Main.NativePrepareEditPatchBuffersExceptOrigin
open DynBrooks RangeTree.RAM FixedScaleController DualPatchFringes NativeEditFringes NativePatchWindowLoad
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation

/-- The saved-origin cell is the one intentional exception to the prepared-window frame. -/
def Result (op : FragmentPass) (U i bo bn : ℕ) (x : Table) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ)
    (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s d : NatState) :=
  let pre := (sequence dec (form x)).take i
  let suf := (sequence dec (form x)).drop (i+before.length)
  let l := NativeEditFringes.left op name pre
  let r := NativeEditFringes.right op name suf
  d.input=s.input ∧ d.output=s.output ∧ Record op name pre suf d ∧
  d.mem savedOrigin=NativePrepareEditPatchBuffers.origin op x dec i ∧
  span d.mem oldSpan bo w side l r before ∧ span d.mem newSpan bn w side l r after ∧
  ∀z,kept U bo bn before.length after.length z → z≠savedOrigin → d.mem z=s.mem z

def Spec := ∀ (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn : ℕ) (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState),
    DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side s →
    NativePrepareEditPatchBuffers.origin op x dec i < a.R →
    (NativePrepareEditPatchBuffers.program op).room ∧ ∃ k d,k ≤ NativePrepareEditPatchBuffers.budget x ∧
      BEval a.R (NativePrepareEditPatchBuffers.program op) s k d ∧
      Result op U i bo bn x dec name before after w side s d
end DynApproxIdx.Main.NativePrepareEditPatchBuffersExceptOrigin


