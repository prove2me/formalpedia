-- Prove2me | Definitions.hex_6b.hex_58.Def_DynApproxIdx_Main_NativeErrataSymbolTagStep
-- name    : DynApproxIdx_Main_NativeErrataSymbolTagStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:46:25.833781+00:00
-- url     : https://prove2.me/theorems/6b58d90d-94b7-527e-aee5-a1dcd4d49cce
-- title:
--   Read an ordered catalog rank and store its divergence symbol tag
-- statement:
--   The RAM obtains the key through the stored identifier and descriptor, computes its live symbol tag, and stores the result at the matching rank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bb.hex_19.Def_DynApproxIdx_Main_NativeErrataSymbolTag
import Definitions.hex_5e.hex_8f.Def_DynApproxIdx_Main_NativeLexCatalogOrder

namespace DynApproxIdx.Main.NativeErrataSymbolTagStep
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativeCatalogSlice (words)
open NativeCatalogSliceWindow (extent data spell)
open NativeAnchorKeyCompare (Source endpoint)
open NativeNumericFormation (wordsAt)

def sourceRow := Expr.load (reg 10+Expr.load (reg 8+reg 14))
def descriptorValue (offset : ℕ) := Expr.load (reg 15+Expr.lit offset)
def setup := cmds [.set 15 sourceRow,.set 0 (descriptorValue 0),.set 1 (descriptorValue 1),
  .set 2 (reg 11),.set 3 (reg 11+1),.set 4 (reg 12)]
def publish := Cmd.store (reg 13+reg 14) (reg 46)
def program (back : Bool) := Cmd.seq setup (.seq (NativeErrataSymbolTag.program back) publish)
def scratch := ([0,1,2,3,4,15] : List ℕ).toFinset ∪ NativeErrataSymbolTag.scratch

def tag (back : Bool) (depth : ℕ) (key : Key) := BatchedErrata.nextKey ((key.text back).drop depth)

structure Input (back : Bool) (R q ordered table tmp dest i id depth height : ℕ) (key : Key) (s : NatState) : Prop where
  memoryLow : 128 ≤ ordered ∧ 128 ≤ table ∧ 128 ≤ tmp ∧ 128 ≤ dest ∧ 128 ≤ key.descriptor ∧ 128 ≤ key.vector
  pointerFit : ordered+i < R ∧ table+id < R ∧ key.descriptor+2 < R
  depthFit : depth+1 < R
  tailFit : tmp+6*key.slices.length < R ∧ dest+i < R
  separate : key.vector+6*key.slices.length ≤ q ∧ q ≤ tmp ∧
    (dest+i < tmp ∨ tmp+6*key.slices.length ≤ dest+i)
  orderedAt : s.mem (ordered+i)=id
  entryAt : s.mem (table+id)=key.descriptor
  keyAt : wordsAt s.mem key.descriptor (key.words back)
  dataAt : wordsAt s.mem key.vector (data key.slices)
  extentFit : extent key.slices < R
  fields : ∀x∈key.slices,endpoint back x.doc.word.length x.start x.size ∧ x.doc.word.length < R ∧ (∀j∈words x,j < R)
  documents : ∀x∈key.slices,Source R q x.doc s.mem ∧ x.doc.height ≤ height ∧ (∀a∈x.doc.word,a+1 < R)
  regs : s.mem 8=ordered ∧ s.mem 10=table ∧ s.mem 11=depth ∧ s.mem 12=tmp ∧ s.mem 13=dest ∧ s.mem 14=i

def Spec : Prop :=
  (∀ (back : Bool) (R q ordered table tmp dest i id depth height : ℕ) (key : Key) (s : NatState),
    Input back R q ordered table tmp dest i id depth height key s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*key.slices.length+4*height+20 ∧ BEval R (program back) s cost d ∧
      d.mem (dest+i)=tag back depth key ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → j≠dest+i → (j < tmp ∨ tmp+6*key.slices.length ≤ j) → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataSymbolTagStep


