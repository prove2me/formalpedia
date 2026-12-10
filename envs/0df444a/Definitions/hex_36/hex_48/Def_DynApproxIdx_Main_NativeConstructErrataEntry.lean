-- Prove2me | Definitions.hex_36.hex_48.Def_DynApproxIdx_Main_NativeConstructErrataEntry
-- name    : DynApproxIdx_Main_NativeConstructErrataEntry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:43:24.550053+00:00
-- url     : https://prove2.me/theorems/36487d0e-1e31-5023-8db0-d0e38ae516ab
-- title:
--   Construct a recursive catalog entry directly from its parent row
-- statement:
--   This fragment creates the requested transformed slice data, reads the original owner through the stored parent descriptor, and publishes a complete catalog entry and link.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bb.hex_df.Def_DynApproxIdx_Main_NativePublishErrataPayload

namespace DynApproxIdx.Main.NativeConstructErrataEntry
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayload (Form pieces tasks material)
open NativeCatalogSliceBatch (capacity)
open NativeCatalogSliceWindow (extent data)
open NativeNumericFormation (wordsAt)

def ownerLoad := Cmd.set 15 (NativeCatalogSliceTask.member 33 3)
def program (back : Bool) (form : Form) :=
  Cmd.seq (NativeErrataPayload.program back (pieces form)) (.seq ownerLoad NativePublishErrataPayload.program)
def scratch := insert 9 (insert 15 (insert 17 (insert 18 NativeCatalogSliceBatch.scratch)))

structure Input (back : Bool) (R table dst depth row link : ℕ) (ref : Key) (src : Entry) (form : Form) (s : NatState) : Prop where
  build : NativeErrataPayload.Input back R table dst depth ref src.key (pieces form) s
  header : 128 ≤ row ∧ row+4 < R
  reference : 128 ≤ link ∧ link < R
  owner : src.owner < R
  keySpan : 128 ≤ src.key.descriptor ∧ src.key.descriptor+4 < R
  ownerAt : wordsAt s.mem src.key.descriptor (src.descriptor back)
  ownerTable : src.key.descriptor+3 < table ∨ table+4*(pieces form).length ≤ src.key.descriptor+3
  ownerDest : src.key.descriptor+3 < dst ∨ dst+6*capacity (tasks back ref src.key depth (pieces form)) ≤ src.key.descriptor+3
  sourceReg : s.mem 33=src.key.descriptor
  rowReg : s.mem 14=row
  linkReg : s.mem 16=link
  separate : (dst+6*capacity (tasks back ref src.key depth (pieces form)) ≤ row ∨ row+4 ≤ dst) ∧
    (link < row ∨ row+4 ≤ link) ∧ (link < dst ∨ dst+6*capacity (tasks back ref src.key depth (pieces form)) ≤ link)
  extentFit : extent (material back ref src.key depth form) < R

def Spec : Prop :=
  (∀ (back : Bool) (R table dst depth row link : ℕ) (ref : Key) (src : Entry) (form : Form) (s : NatState),
    Input back R table dst depth row link ref src form s →
    let ts:=tasks back ref src.key depth (pieces form)
    let out:=material back ref src.key depth form
    let entry : Entry := ⟨⟨row,dst,out⟩,src.owner⟩
    ∃ (cost : ℕ) (d : NatState),cost ≤ 18*capacity ts+16*(pieces form).length+13 ∧ BEval R (program back form) s cost d ∧
      wordsAt d.mem row (entry.descriptor back) ∧ d.mem link=row ∧ wordsAt d.mem dst (data out) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → j≠link → (j < row ∨ row+4 ≤ j) → (j < table ∨ table+4*(pieces form).length ≤ j) →
        (j < dst ∨ dst+6*capacity ts ≤ j) → d.mem j=s.mem j) ∧ ∀back form,(program back form).room
end DynApproxIdx.Main.NativeConstructErrataEntry


