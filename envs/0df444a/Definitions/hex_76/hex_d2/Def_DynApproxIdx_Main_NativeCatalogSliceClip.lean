-- Prove2me | Definitions.hex_76.hex_d2.Def_DynApproxIdx_Main_NativeCatalogSliceClip
-- name    : DynApproxIdx_Main_NativeCatalogSliceClip
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:33:03.755791+00:00
-- url     : https://prove2.me/theorems/76d2b7d5-7438-57fd-843f-472c00164213
-- title:
--   Clip a physical catalog-slice descriptor in either orientation
-- statement:
--   The RAM emits a six-word descriptor for the selected interval of a stored slice while keeping the document and directory references.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5e.hex_ab.Def_DynApproxIdx_Main_NativeCatalogSlice
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

namespace DynApproxIdx.Main.NativeCatalogSliceClip
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeCatalogSlice NativeAnchorKeyCompare
open NativeNumericFormation (wordsAt)

def clip (back : Bool) (x : Slice) (l r : ℕ) : Slice :=
  {x with start:=position back x.start l,size:=r-l}

def fields (back : Bool) : List Expr :=
  [atWord 26 0,atWord 26 1,atWord 26 2,atWord 26 3,coord back (atWord 26 4) (reg 28),reg 29-reg 28]
def program (back : Bool) := SignatureArena.emitFields 27 0 (fields back)

structure Input (R src dst l r : ℕ) (x : Slice) (s : NatState) : Prop where
  srcLo : 128 ≤ src
  srcHi : src+6 < R
  dstLo : 128 ≤ dst
  dstHi : dst+6 < R
  apart : src+6 ≤ dst ∨ dst+6 ≤ src
  inRow : wordsAt s.mem src (words x)
  bounded : ∀j∈words x,j < R
  source : s.mem 26=src
  destination : s.mem 27=dst
  lower : s.mem 28=l
  upper : s.mem 29=r

def Spec : Prop :=
  (∀ (back : Bool) (x : Slice) (l r : ℕ),l ≤ r → r ≤ x.size → endpoint back x.doc.word.length x.start x.size →
    let y:=clip back x l r
    view back y=((view back x).drop l).take (r-l) ∧ endpoint back y.doc.word.length y.start y.size) ∧
  (∀ (back : Bool) (R src dst l r : ℕ) (x : Slice) (s : NatState),
    l ≤ r → r ≤ x.size → endpoint back x.doc.word.length x.start x.size → x.doc.word.length < R →
    Input R src dst l r x s →
    ∃ d,BEval R (program back) s 6 d ∧ wordsAt d.mem dst (words (clip back x l r)) ∧
      (∀j∈words (clip back x l r),j < R) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,(j < dst ∨ dst+6 ≤ j) → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeCatalogSliceClip


