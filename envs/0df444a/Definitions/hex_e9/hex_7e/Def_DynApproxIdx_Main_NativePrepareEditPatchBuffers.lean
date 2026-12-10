-- Prove2me | Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers
-- name    : DynApproxIdx_Main_NativePrepareEditPatchBuffers
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:23:25.285191+00:00
-- url     : https://prove2.me/theorems/e97e8c5d-8886-52d7-a1c8-38eb9221c00e
-- title:
--   Physical edit-fringe preparation and saved parent rank
-- statement:
--   The existing dual-fringe reader computes the exact retained endpoints, and one bounded store preserves the rank of the first changed parent across later compression stages.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativePrepareEditPatchBuffers
open DynBrooks RangeTree.RAM FixedScaleController DualPatchFringes NativeEditFringes NativePatchWindowLoad
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation

def program (op : FragmentPass) := Cmd.seq (DualPatchFringes.program (NativeParseInfo.kind op)) keepOrigin

def origin (op : FragmentPass) (x : Table) (dec : ℕ→ParseSymbol) (i : ℕ) :=
  NativeEditFringes.origin op ((sequence dec (form x)).take i)

def budget (x : Table) := 96*(levels (form x)+1)+83

def Result (op : FragmentPass) (U i bo bn : ℕ) (x : Table) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ)
    (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s d : NatState) :=
  let pre:=(sequence dec (form x)).take i
  let suf:=(sequence dec (form x)).drop (i+before.length)
  let l:=NativeEditFringes.left op name pre
  let r:=NativeEditFringes.right op name suf
  d.input=s.input ∧ d.output=s.output ∧ Record op name pre suf d ∧ d.mem savedOrigin=origin op x dec i ∧
  span d.mem oldSpan bo w side l r before ∧ span d.mem newSpan bn w side l r after ∧
  ∀z,kept U bo bn before.length after.length z → z≠savedOrigin → d.mem z=s.mem z

def Spec := ∀ (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn : ℕ) (before after : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState),
    DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side s →
    origin op x dec i < a.R →
    (program op).room ∧ ∃ k d,k ≤ budget x ∧ BEval a.R (program op) s k d ∧ Result op U i bo bn x dec name before after w side s d
end DynApproxIdx.Main.NativePrepareEditPatchBuffers


