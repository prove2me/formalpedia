-- Prove2me | Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:08:15.091299+00:00
-- url     : https://prove2.me/theorems/f4f3bea6-feb3-5015-97ef-2f14c409ea63
-- title:
--   The first empty-context prepared compiler input
-- statement:
--   For a canonical one-letter edit whose selected parse table is the absent initial root, every endpoint context is empty. The width and side-plane edge facts follow vacuously, so the remaining physical layout and prepared-buffer facts suffice to construct the dual-fringe compiler input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedEmptyContextInput
open NativeGoodCanonicalPreparedPatchInput NativeGoodCanonicalEditStartPrepared
open NativeGoodTextImage NativeLetterIngress NativeNumericFormation NativePatchRelay
open DualPatchFringes OrderedNameTable NativeMeasuredSplice NativeEditFringes
open DirectoryParseRepair
open FixedScaleController (PassRow rowAddress)
open RangeTree.RAM

/-- The physical layout fields of a canonical prepared patch, omitting only the endpoint
edge-cell facts. -/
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

/-- For the first update, the absent initial parse root has no old or new fringe context.
Thus all non-edge physical layout facts suffice to construct the compiler input. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (ts : List ℕ) (L : List ParseSymbol)
    (parseNames : ℕ → ParseSymbol → ℕ) (e : NativeLetterIngress.Edit)
    (i bo bn : ℕ) (u d : NatState) (L' : List ParseSymbol),
    NativeGoodCanonicalEditStartPrepared.WindowResult ops ts L parseNames e i bo bn u d L' →
    ∀ (op : FragmentPass) (a : NativeMeasuredSplice.Arena) (D j H top U : ℕ)
      (row : PassRow) (x : OrderedNameTable.Table) (done : Finset ℕ)
      (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
      (before after : List ℕ),
      x = none →
      before = List.replicate e.oldLength (u.mem 56) →
      after = List.replicate e.newLength (u.mem 56) →
      Layout op a D j H top U row x done dec name i bo bn before after
        (spelling L') (fun _ => false) d →
      DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after
        (spelling L') (fun _ => false) d

end DynApproxIdx.Main.NativeGoodCanonicalPreparedEmptyContextInput


