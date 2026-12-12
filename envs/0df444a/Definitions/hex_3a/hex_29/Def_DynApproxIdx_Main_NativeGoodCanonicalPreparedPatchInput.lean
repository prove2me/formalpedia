-- Prove2me | Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:38:14.825936+00:00
-- url     : https://prove2.me/theorems/3a29b632-48cd-5cfd-b212-e4cdab9ae7a9
-- title:
--   Prepared canonical words complete the dual-fringe input
-- statement:
--   Suppose a good edit has prepared the old and new one-letter windows under a canonical name map. If the remaining directory, arena, readiness, bounds, and edge-plane layout facts are supplied, then the prepared source words fill the old and new buffers and yield the full dual-fringe RAM input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput
open NativeGoodCanonicalEditStartPrepared NativeGoodTextImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeNumericFormation NativeMeasuredSplice NativeEditFringes
open NativePatchRelay DualPatchFringes OrderedNameTable PreparedParseContexts
open DirectoryParseRepair FixedScaleController NativeRunBoundaries
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- All non-buffer hypotheses for a dual-fringe input. The prepared good-edit theorem supplies
the two source arrays; this record contains the directory, arena, readiness, and context layout. -/
structure Layout (op : FragmentPass) (a : NativeMeasuredSplice.Arena)
    (D j H top U : ℕ) (row : PassRow) (x : OrderedNameTable.Table)
    (done : Finset ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (i bo bn : ℕ) (before after : List ℕ) (w : ℕ → ℕ) (side : ℕ → Bool)
    (s : NatState) : Prop where
  control : windowData U row D j H i before.length after.length bo bn s.mem
  arena : Enough a
  ordinal : j < H
  directory : 160 ≤ D
  sourceFloor : minSource D H ≤ top
  sourceCapacity : top ≤ a.limit
  heapLimit : a.limit = U
  height : H = a.heightBound
  plane : row.companion = a.C
  levelFit : i < a.R
  oldFit : before.length < a.R
  newFit : after.length < a.R
  extent : scratch U + 67 < a.R
  planeGap : MeasuredSpliceCompanion.base a.C a.limit + 32 ≤ scratch U + 16
  upperBits : sideBase U H row < a.R
  bottomBits : scratch U + 67 ≤ sideBase U H row
  dictionary : SignatureArena.optionPlaced a.B a.R top s (rowAddress D j) x
  tree : Healthy (NativeParseInfo.kind op) a top s.mem done
  ready : rootReady s.mem done (rowAddress D j) x
  measured : lookupReady (NativeParseInfo.kind op) a s.mem (rowAddress D j) x
  faithful : ∀ t ∈ x, PreparedParseContexts.faithful op dec name (SignatureArena.encode t)
  oldWindow : Band a.R bo before
  newWindow : Band a.R bn after
  oldBeyond : scratch U + 67 ≤ bo - 3
  newBeyond : scratch U + 67 ≤ bn - 3
  disjoint : ∀ z, active bo before.length z → ¬active bn after.length z
  controls :
    let xs := NativeEditFringes.sequence dec (DualPatchFringes.form x)
    let l := NativeEditFringes.left op name (xs.take i)
    let r := NativeEditFringes.right op name (xs.drop (i + before.length))
    edgeCells a.R (widths U) (sideBase U H row) bo before.length w side s l r ∧
    edgeCells a.R (widths U) (sideBase U H row) bn after.length w side s l r ∧
    ∀ id ∈ one l ++ one r, widths U + id < scratch U

/-- The accepted good-edit ingress supplies canonical source words for the old and new
one-letter windows. Once the remaining physical layout is supplied, those words complete the
full `DualPatchFringes.Input` record. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : NativeLetterIngress.Edit)
    (i bo bn : ℕ) (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d L' →
    ∀ (op : FragmentPass) (a : NativeMeasuredSplice.Arena) (D j H top U : ℕ)
      (row : PassRow) (x : OrderedNameTable.Table) (done : Finset ℕ)
      (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
      (before after : List ℕ),
      before = List.replicate e.oldLength (u.mem 56) →
      after = List.replicate e.newLength (u.mem 56) →
      NativeGoodCanonicalPreparedPatchInput.Layout op a D j H top U row x done dec name i bo bn before after
        (spelling L') (fun _ => false) d →
      DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after
        (spelling L') (fun _ => false) d

end DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput


