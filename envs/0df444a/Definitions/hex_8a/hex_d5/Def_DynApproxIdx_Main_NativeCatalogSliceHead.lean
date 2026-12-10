-- Prove2me | Definitions.hex_8a.hex_d5.Def_DynApproxIdx_Main_NativeCatalogSliceHead
-- name    : DynApproxIdx_Main_NativeCatalogSliceHead
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:14.136778+00:00
-- url     : https://prove2.me/theorems/8ad5d9e1-9f61-5991-8216-dc1ff9f91acc
-- title:
--   Read the actual leading symbol of a physical catalog slice
-- statement:
--   The RAM reads the root, inverse dictionary and orientation-specific ordinal from a stored slice. The returned raw symbol is the first letter of that slice.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5e.hex_ab.Def_DynApproxIdx_Main_NativeCatalogSlice

namespace DynApproxIdx.Main.NativeCatalogSliceHead
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeCatalogSlice (Slice atSlice atWord)
open NativeAnchorKeyCompare (Source endpoint)

def position (back : Bool) := if back then atWord 26 4-1 else atWord 26 4
def setup (back : Bool) :=
  cmds [.set 38 (atWord 26 2),.set 39 (position back),.set 48 (atWord 26 3)]
def program (back : Bool) := Cmd.seq (setup back) NativeLetterIngress.rawOrdinal
def scratch := ([38,39,46,48,56] : List ℕ).toFinset

structure Input (back : Bool) (R q src : ℕ) (x : Slice) (s : NatState) : Prop where
  srcLo : 128 ≤ src
  srcHi : src+6 < R
  ceiling : q < R
  descriptor : atSlice s.mem src x
  register : s.mem 26=src
  positive : 0 < x.size
  ends : endpoint back x.doc.word.length x.start x.size
  document : Source R q x.doc s.mem

def Spec : Prop :=
  (∀ (back : Bool) (R q src : ℕ) (x : Slice) (s : NatState),Input back R q src x s →
    ∃ (cost a : ℕ) (d : NatState),cost ≤ 4*x.doc.height+6 ∧ BEval R (program back) s cost d ∧
      (NativeCatalogSlice.view back x).head?=some a ∧ d.mem 46=a ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeCatalogSliceHead


