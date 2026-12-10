-- Prove2me | Definitions.hex_42.hex_90.Def_DynApproxIdx_Main_NativeCatalogSliceWindowStep
-- name    : DynApproxIdx_Main_NativeCatalogSliceWindowStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:37:21.565536+00:00
-- url     : https://prove2.me/theorems/42909192-0ed2-50be-b19d-2d1651ea1bd9
-- title:
--   Process one descriptor while materializing a clipped catalog window
-- statement:
--   The RAM clips the current slice to the window and advances the source cursor. It emits one descriptor only when the slice contributes letters.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_NativeCatalogSliceWindow

namespace DynApproxIdx.Main.NativeCatalogSliceWindowStep
open RangeTree.RAM
open NativeCatalogSlice NativeAnchorKeyCompare
open NativeNumericFormation (wordsAt)
open NativeCatalogSliceWindow (step scratch data)

def picked (back : Bool) (x : Slice) (l r seen : ℕ) :=
  let a:=min x.size (l-seen)
  let b:=min x.size (r-seen)
  if a<b then [NativeCatalogSliceClip.clip back x a b] else []

structure Input (back : Bool) (R src dst l r i written seen : ℕ) (x : Slice) (s : NatState) : Prop where
  srcLo : 128 ≤ src
  srcHi : src+6*i+6 < R
  dstLo : 128 ≤ dst
  dstHi : dst+6*written+6 < R
  separate : src+6*i+6 ≤ dst+6*written ∨ dst+6*written+6 ≤ src+6*i
  order : l ≤ r
  length : r < R ∧ seen+x.size < R
  slice : endpoint back x.doc.word.length x.start x.size
  wordFit : x.doc.word.length < R
  fields : ∀j∈words x,j < R
  row : wordsAt s.mem (src+6*i) (words x)
  state : s.mem 0=src ∧ s.mem 2=l ∧ s.mem 3=r ∧ s.mem 4=dst ∧ s.mem 5=i ∧ s.mem 6=seen ∧ s.mem 7=written

def Spec : Prop :=
  (∀ (back : Bool) (R src dst l r i written seen : ℕ) (x : Slice) (s : NatState),
    Input back R src dst l r i written seen x s →
    let out:=picked back x l r seen
    ∃ (cost : ℕ) (d : NatState),cost ≤ 14 ∧ BEval R (step back) s cost d ∧
      wordsAt d.mem (dst+6*written) (data out) ∧ d.mem 5=i+1 ∧ d.mem 6=seen+x.size ∧ d.mem 7=written+out.length ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀j,j ∉ NativeCatalogSliceWindow.scratch → (j < dst+6*written ∨ dst+6*written+6*out.length ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(step back).room
end DynApproxIdx.Main.NativeCatalogSliceWindowStep


