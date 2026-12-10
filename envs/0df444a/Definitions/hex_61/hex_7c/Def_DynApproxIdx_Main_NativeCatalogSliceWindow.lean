-- Prove2me | Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_NativeCatalogSliceWindow
-- name    : DynApproxIdx_Main_NativeCatalogSliceWindow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:34:46.742697+00:00
-- url     : https://prove2.me/theorems/617cfdac-a04f-58fa-acca-3db521042b25
-- title:
--   Materialize a clipped vector of physical catalog descriptors
-- statement:
--   A linear RAM scan writes the compact view of a requested interval in either orientation. Each output descriptor is valid and retains the original document references.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_76.hex_d2.Def_DynApproxIdx_Main_NativeCatalogSliceClip

namespace DynApproxIdx.Main.NativeCatalogSliceWindow
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeCatalogSlice
open NativeAnchorKeyCompare (endpoint)
open NativeCatalogSliceClip (clip)
open NativeFragmentSplit (emin)
open NativeNumericFormation (wordsAt)

def extent (xs : List Slice) := (xs.map Slice.size).sum
def spell (back : Bool) (xs : List Slice) := xs.flatMap (NativeCatalogSlice.view back)
def data (xs : List Slice) := xs.flatMap words

def window (back : Bool) : List Slice → ℕ → ℕ → List Slice
  | [],_,_ => []
  | x::xs,l,r =>
    let a:=min x.size l
    let b:=min x.size r
    let tail:=window back xs (l-x.size) (r-x.size)
    if a<b then clip back x a b::tail else tail

def Semantic : Prop :=
  ∀ (back : Bool) (xs : List Slice) (l r : ℕ),l ≤ r →
    (∀x∈xs,endpoint back x.doc.word.length x.start x.size) →
    spell back (window back xs l r)=((spell back xs).drop l).take (r-l) ∧ (window back xs l r).length ≤ xs.length ∧
    ∀ x∈window back xs l r,endpoint back x.doc.word.length x.start x.size

def init := cmds [.set 5 0,.set 6 0,.set 7 0]
def configure := cmds [.set 26 (reg 0+6*reg 5),.set 27 (reg 4+6*reg 7),
  .set 28 (emin (atWord 26 5) (reg 2-reg 6)),.set 29 (emin (atWord 26 5) (reg 3-reg 6))]
def copy (back : Bool) := Cmd.ifLt (reg 28) (reg 29) (.seq (NativeCatalogSliceClip.program back) (incr 7)) .skip
def advance := cmds [.set 6 (reg 6+atWord 26 5),incr 5]
def step (back : Bool) := Cmd.seq configure (.seq (copy back) advance)
def loop (back : Bool) := Cmd.whileLt (reg 5) (reg 1) (step back)
def program (back : Bool) := Cmd.seq init (loop back)

structure Input (back : Bool) (R src dst l r : ℕ) (xs : List Slice) (s : NatState) : Prop where
  srcLo : 128 ≤ src
  srcHi : src+6*xs.length < R
  dstLo : 128 ≤ dst
  dstHi : dst+6*xs.length < R
  apart : src+6*xs.length ≤ dst ∨ dst+6*xs.length ≤ src
  ends : l ≤ r ∧ r < R
  extentFit : extent xs < R
  rows : wordsAt s.mem src (data xs)
  fields : ∀x∈xs,endpoint back x.doc.word.length x.start x.size ∧ x.doc.word.length < R ∧ (∀j∈words x,j < R)
  registers : s.mem 0=src ∧ s.mem 1=xs.length ∧ s.mem 2=l ∧ s.mem 3=r ∧ s.mem 4=dst

def scratch := ([5,6,7,26,27,28,29] : List ℕ).toFinset

def Physical : Prop :=
  (∀ (back : Bool) (R src dst l r : ℕ) (xs : List Slice) (s : NatState),Input back R src dst l r xs s →
    let ys:=window back xs l r
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*xs.length+4 ∧ BEval R (program back) s cost d ∧
      wordsAt d.mem dst (data ys) ∧ d.mem 7=ys.length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j ∉ scratch → (j < dst ∨ dst+6*xs.length ≤ j) → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeCatalogSliceWindow


