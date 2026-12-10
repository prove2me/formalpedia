-- Prove2me | Definitions.hex_bb.hex_19.Def_DynApproxIdx_Main_NativeErrataSymbolTag
-- name    : DynApproxIdx_Main_NativeErrataSymbolTag
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:42:45.597451+00:00
-- url     : https://prove2.me/theorems/bb194976-e8a0-58a2-8dbc-01eb0b91e810
-- title:
--   Compute a physical symbol-routing tag at an errata divergence depth
-- statement:
--   The RAM reads the first letter beyond the chosen depth and encodes it with a reserved value for an exhausted key.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_NativeCatalogSliceWindow
import Definitions.hex_8a.hex_d5.Def_DynApproxIdx_Main_NativeCatalogSliceHead
import Definitions.hex_e3.hex_ff.Def_DynApproxIdx_Main_BatchedErrataSearch

namespace DynApproxIdx.Main.NativeErrataSymbolTag
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeCatalogSlice (Slice)
open NativeCatalogSliceWindow (spell)
open NativeAnchorKeyCompare (Source)

def readHead (back : Bool) := Cmd.seq (.set 26 (reg 4)) (.seq (NativeCatalogSliceHead.program back) (incr 46))
def finish (back : Bool) := Cmd.ifLt 0 (reg 7) (readHead back) (.set 46 0)
def program (back : Bool) := Cmd.seq (NativeCatalogSliceWindow.program back) (finish back)
def scratch := NativeCatalogSliceWindow.scratch ∪ NativeCatalogSliceHead.scratch

structure Input (back : Bool) (R q src tmp depth height : ℕ) (xs : List Slice) (s : NatState) : Prop where
  clip : NativeCatalogSliceWindow.Input back R src tmp depth (depth+1) xs s
  documentsBelow : q ≤ tmp
  documents : ∀ x∈xs,Source R q x.doc s.mem ∧ x.doc.height ≤ height ∧ (∀ a∈x.doc.word,a+1 < R)

def Spec : Prop :=
  (∀ (back : Bool) (R q src tmp depth height : ℕ) (xs : List Slice) (s : NatState),
    Input back R q src tmp depth height xs s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*xs.length+4*height+13 ∧ BEval R (program back) s cost d ∧
      d.mem 46=BatchedErrata.nextKey ((spell back xs).drop depth) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → (j < tmp ∨ tmp+6*xs.length ≤ j) → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataSymbolTag


