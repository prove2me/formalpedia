-- Prove2me | Definitions.hex_69.hex_e5.Def_DynApproxIdx_Main_NativePreparedPatchWindowInputs
-- name    : DynApproxIdx_Main_NativePreparedPatchWindowInputs
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T21:33:46.710554+00:00
-- url     : https://prove2.me/theorems/69e5158f-5bc3-5dda-beb0-26320e9e4fd6
-- title:
--   Prepared dual-fringe buffers provide patch-window loader inputs
-- statement:
--   After the dual-fringe routine prepares the old and new windows, its recorded source spans provide the exact word arrays required by the patch-window loader. Given the remaining arena, dictionary, and address-layout conditions, both loader inputs follow.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers

namespace DynApproxIdx.Main.NativePreparedPatchWindowInputs
open NativePrepareEditPatchBuffers NativePatchWindowLoad NativeNumericFormation
open NativeNumericBatch (wordCharge)
open NativeEditFringes NativeRunBoundaries OrderedNameTable SignatureArena RangeTree.RAM
open FixedScaleController

/-- All fields of a patch-window load input except the source words produced by buffer
preparation itself. -/
def Layout (R B top last U src root : ℕ) (which : Window)
    (w : ℕ → ℕ) (side : ℕ → Bool) (mode : Pass) (a b : Edge)
    (xs : List ℕ) (t : Table) (s : NatState) : Prop :=
  157 < R ∧
  (s.mem (header + 10) = B ∧ s.mem (header + 8) = top ∧
    s.mem (header + 9) = root ∧ s.mem (limitField which) = last) ∧
  src = U - 3 * a.toList.length ∧ 131 ≤ U ∧
  (B^3 < R ∧ B < R ∧ 2 < B) ∧ 128 ≤ top ∧
  (top + wordCharge (count t + (narrow a b xs).length) * (narrow a b xs).length < src ∧
    src + 9 * (narrow a b xs).length ≤ last ∧ last < R) ∧
  ((narrow a b xs).length < B ∧
    (∀ x ∈ narrow a b xs, x < B) ∧
    NativeNumericFormation.mass w (narrow a b xs) < R ∧
    count t + (narrow a b xs).length + 1 < R) ∧
  optionPlaced B R top (s.put 50 root) 50 t ∧
  (mode = Pass.runs →
    (expanded a b xs).length < B ∧ NativeNumericFormation.mass w (expanded a b xs) < R ∧
      s.mem 62 = extra a ∧ s.mem 63 = extra b)

/-- The dual-fringe preparation writes precisely the old and new source windows required by
the native patch-window loader. All remaining loader premises are the explicit physical-layout
obligations in `Layout`. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (U i bo bn : ℕ) (x : Table)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (before after : List ℕ) (w : ℕ → ℕ) (side : ℕ → Bool)
    (s d : NatState),
    Result op U i bo bn x dec name before after w side s d →
    ∀ (R B top root oldLast newLast oldSrc newSrc : ℕ) (mode : Pass)
      (L : List ParseSymbol),
      let pre := (NativeEditFringes.sequence dec (DualPatchFringes.form x)).take i
      let suf := (NativeEditFringes.sequence dec (DualPatchFringes.form x)).drop (i + before.length)
      let left := NativeEditFringes.left op name pre
      let right := NativeEditFringes.right op name suf
      Layout R B top oldLast bo oldSrc root .old w side mode left right before x d →
      Layout R B top newLast bn newSrc root .new w side mode left right after x d →
      NativePatchWindowLoad.Input R B top oldLast bo oldSrc root .old w side mode
        left right before x d ∧
      NativePatchWindowLoad.Input R B top newLast bn newSrc root .new w side mode
        left right after x d

end DynApproxIdx.Main.NativePreparedPatchWindowInputs


