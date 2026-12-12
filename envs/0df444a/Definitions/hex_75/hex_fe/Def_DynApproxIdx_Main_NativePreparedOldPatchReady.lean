-- Prove2me | Definitions.hex_75.hex_fe.Def_DynApproxIdx_Main_NativePreparedOldPatchReady
-- name    : DynApproxIdx_Main_NativePreparedOldPatchReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T21:46:30.650475+00:00
-- url     : https://prove2.me/theorems/75fedd7e-99d8-5597-bb88-09a10762de03
-- title:
--   Prepared edit supplies old-side patch execution readiness
-- statement:
--   The prepared old text buffer supplies the loader input for old-side native patch execution. Given the explicit physical layout, model, spelling, edge, width and side-plane facts, the old side satisfies the executor readiness contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_69.hex_e5.Def_DynApproxIdx_Main_NativePreparedPatchWindowInputs
import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativePreparedOldPatchReady
open NativePreparedPatchWindowInputs NativePrepareEditPatchBuffers NativeExecutePatchPair
open NativePatchWindowLoad NativeNumericFormation NativeEditFringes NativeRunBoundaries
open NativePatchEmission NumericParsePass OrderedNameTable SignatureArena DynBrooks

/-- The old side of a prepared dual-buffer edit is ready for native patch execution once its
window layout and vocabulary/edge semantics are established. -/
def Spec : Prop :=
  ∀ (σ R : ℕ) (op : FragmentPass) (U i bo bn : ℕ) (t : Table)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (before after : List ℕ) (oldText newText : List ParseSymbol)
    (w : ℕ → ℕ) (side : ℕ → Bool) {bits : ℕ} (s d : Config bits),
    Result op U i bo bn t dec name before after w side (observe s) (observe d) →
    ∀ (B top root oldLast newLast oldSrc newSrc : ℕ) (mode : Pass)
      (L : List ParseSymbol) (S : Finset ParseSymbol)
      (left right : Option FragmentRow) (e : Edges) (x : WindowData),
      let pre := (NativeEditFringes.sequence dec (DualPatchFringes.form t)).take i
      let suf := (NativeEditFringes.sequence dec (DualPatchFringes.form t)).drop (i + before.length)
      e.lower = NativeEditFringes.left op name pre →
      e.upper = NativeEditFringes.right op name suf →
      e.mode = mode →
      e.left = left → e.right = right → e.side = S →
      x.ids = before → x.text = oldText → x.middle = bo →
      x.source = oldSrc → x.limit = oldLast →
      R = RangeTree.RAM.cap σ → 157 < top → 157 < oldSrc →
      Layout R B top oldLast bo oldSrc root .old w side mode e.lower e.upper before t (observe d) →
      Layout R B top newLast bn newSrc root .new w side mode e.lower e.upper after t (observe d) →
      models t L → spells L before oldText →
      edgeMatches L e.lower left → edgeMatches L e.upper right →
      (∀ j a, L[j]? = some a → w j = a.spell.length) →
      (mode = Pass.pairs → ∀ j a, L[j]? = some a → (side j = true ↔ a ∈ S)) →
      Ready σ B top root .old e x w side t L d

end DynApproxIdx.Main.NativePreparedOldPatchReady


