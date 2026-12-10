-- Prove2me | Definitions.hex_c7.hex_92.Def_DynApproxIdx_Main_NativeRetainedMajorityRow
-- name    : DynApproxIdx_Main_NativeRetainedMajorityRow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:08:29.044431+00:00
-- url     : https://prove2.me/theorems/c792a5ea-2a50-5783-b32e-687384bbb17b
-- title:
--   Materialize the retained majority reference as a native catalog row
-- statement:
--   The RAM reads the majority search result, clips the selected key, and publishes a complete reference row with the retained word length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bb.hex_df.Def_DynApproxIdx_Main_NativePublishErrataPayload

namespace DynApproxIdx.Main.NativeRetainedMajorityRow
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeCatalogSliceWindow (window data extent)
open NativeCatalogSlice (words)
open NativeNumericFormation (wordsAt)
open NativeAnchorKeyCompare (endpoint)

def pick := Expr.load (value 24+value 20)
def prepare := cmds [.set 33 pick,.set 0 (NativeCatalogSliceTask.member 33 0),.set 1 (NativeCatalogSliceTask.member 33 1),
  .set 2 0,.set 3 (value 22),.set 4 (reg 10)]
def bind := cmds [.set 12 (reg 7),.set 15 0]
def program (back : Bool) :=
  Cmd.seq prepare (.seq (NativeCatalogSliceWindow.program back) (.seq bind NativePublishErrataPayload.program))
def scratch := ([0,1,2,3,4,12,15,17,18,33] : List ℕ).toFinset ∪ NativeCatalogSliceWindow.scratch

structure Input (back : Bool) (R g table id keep dst row link : ℕ) (key : Key) (s : NatState) : Prop where
  header : 128 ≤ g ∧ g+25 < R
  bounds : 128 ≤ table ∧ table+id < R ∧ 128 ≤ key.descriptor ∧ key.descriptor+3 < R
  vector : 128 ≤ key.vector ∧ key.vector+6*key.slices.length < R ∧ 128 ≤ dst ∧ dst+6*key.slices.length < R
  length : keep ≤ (key.text back).length ∧ (key.text back).length < R
  publish : 128 ≤ row ∧ row+4 < R ∧ 128 ≤ link ∧ link < R
  disjoint : (key.vector+6*key.slices.length ≤ dst ∨ dst+6*key.slices.length ≤ key.vector) ∧
    (dst+6*key.slices.length ≤ row ∨ row+4 ≤ dst) ∧ (link < row ∨ row+4 ≤ link) ∧
    (link < dst ∨ dst+6*key.slices.length ≤ link)
  keyRef : s.mem (table+id)=key.descriptor
  keyWords : wordsAt s.mem key.descriptor (key.words back)
  stored : wordsAt s.mem key.vector (data key.slices)
  extentFit : extent key.slices < R
  fields : ∀x∈key.slices,endpoint back x.doc.word.length x.start x.size ∧ x.doc.word.length < R ∧ (∀j∈words x,j < R)
  registers : s.mem 6=g ∧ s.mem (g+24)=table ∧ s.mem (g+20)=id ∧ s.mem (g+22)=keep ∧
    s.mem 10=dst ∧ s.mem 14=row ∧ s.mem 16=link

def Spec : Prop :=
  (∀ (back : Bool) (R g table id keep dst row link : ℕ) (key : Key) (s : NatState),
    Input back R g table id keep dst row link key s →
    let xs:=window back key.slices 0 keep
    let ref : Entry := ⟨⟨row,dst,xs⟩,0⟩
    ∃ (cost : ℕ) (d : NatState),cost ≤ 18*key.slices.length+20 ∧ BEval R (program back) s cost d ∧
      ref.key.text back=(key.text back).take keep ∧ (ref.key.text back).length=keep ∧
      wordsAt d.mem row (ref.descriptor back) ∧ d.mem link=row ∧ wordsAt d.mem dst (data xs) ∧
      (∀x∈xs,endpoint back x.doc.word.length x.start x.size) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → j≠link → (j < row ∨ row+4 ≤ j) → (j < dst ∨ dst+6*key.slices.length ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeRetainedMajorityRow


