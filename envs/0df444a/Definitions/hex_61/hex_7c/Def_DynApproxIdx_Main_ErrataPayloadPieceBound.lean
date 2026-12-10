-- Prove2me | Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_ErrataPayloadPieceBound
-- name    : DynApproxIdx_Main_ErrataPayloadPieceBound
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:03:30.311286+00:00
-- url     : https://prove2.me/theorems/617cd757-96d8-5209-b498-8cc974e57ddb
-- title:
--   Bound slice-descriptor growth along an errata path
-- statement:
--   Insertion or substitution adds at most two descriptors, deletion adds at most one, and suffix or tail steps preserve the bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_58.Def_DynApproxIdx_Main_NativeErrataPayload

namespace DynApproxIdx.Main.ErrataPayloadPieceBound
open NativeLexCatalogOrder (Key)
open NativeErrataPayload (Form material)
open NativeCatalogSlice (Slice)
open NativeCatalogSliceWindow (window)

def Spec : Prop :=
  (∀ (back : Bool) (xs : List Slice) (u v r : ℕ),u ≤ v →
    (window back xs 0 u).length+(window back xs v r).length ≤ xs.length+1) ∧
  (∀ (back : Bool) (xs : List Slice) (d : ℕ),NativeErrataSliceCopies.valid back xs →
    (window back xs d (d+1)).length ≤ 1) ∧
  ∀ (back : Bool) (ref key : Key) (d : ℕ) (f : Form),
    NativeErrataSliceCopies.valid back ref.slices →
    (material back ref key d f).length ≤ key.slices.length +
      match f with
      | .insertion | .substitution => 2
      | .deletion => 1
      | .suffix | .tail => 0
end DynApproxIdx.Main.ErrataPayloadPieceBound


