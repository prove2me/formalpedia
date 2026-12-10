-- Prove2me | Definitions.hex_62.hex_4a.Def_DynApproxIdx_Main_NativeErrataSliceCopies
-- name    : DynApproxIdx_Main_NativeErrataSliceCopies
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:39:10.299399+00:00
-- url     : https://prove2.me/theorems/624a4cf4-6901-5071-8a7d-77dde00898d1
-- title:
--   Represent errata divergence copies by clipped catalog slices
-- statement:
--   The compact insertion, deletion and substitution copies preserve the declared spelling, order, and multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_NativeCatalogSliceWindow
import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

namespace DynApproxIdx.Main.NativeErrataSliceCopies
open NativeCatalogSlice (Slice)
open NativeCatalogSliceWindow (spell window extent)
open NativeAnchorKeyCompare (endpoint)

def valid (back : Bool) (xs : List Slice) : Prop :=
  ∀ x ∈ xs, endpoint back x.doc.word.length x.start x.size

def copies (back : Bool) (ref key : List Slice) (d refLen keyLen : ℕ) : List (List Slice) :=
  if d < refLen then
    let before := window back key 0 d
    let insert := window back ref d (d+1)
    if d < keyLen then
      let after := window back key d keyLen
      let tail := window back key (d+1) keyLen
      [before++insert++after,before++tail,before++insert++tail]
    else [before++insert]
  else []

def Exact : Prop :=
  ∀ (back : Bool) (ref key : List Slice), valid back ref → valid back key →
    let d := ErrataDivergence.lcp (spell back ref) (spell back key)
    let out := copies back ref key d (extent ref) (extent key)
    out.map (spell back) = ErrataDivergence.copies (spell back ref) (spell back key) ∧
    (∀ row ∈ out, valid back row) ∧ (out.map List.length).sum ≤ 6*key.length+2*ref.length
end DynApproxIdx.Main.NativeErrataSliceCopies


