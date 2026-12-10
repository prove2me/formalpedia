-- Prove2me | Definitions.hex_bb.hex_df.Def_DynApproxIdx_Main_NativePublishErrataPayload
-- name    : DynApproxIdx_Main_NativePublishErrataPayload
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:42:11.833337+00:00
-- url     : https://prove2.me/theorems/bbdf1d1c-235c-557e-9f93-a9049513287a
-- title:
--   Publish a transformed vector as a catalog entry with its owner
-- statement:
--   The RAM measures the actual vector and installs the catalog descriptor and its reference. The vector remains available to comparison and search.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_58.Def_DynApproxIdx_Main_NativeErrataPayload
import Definitions.hex_52.hex_84.Def_DynApproxIdx_Main_NativePublishTerminalCatalog

namespace DynApproxIdx.Main.NativePublishErrataPayload
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeCatalogSlice (Slice)
open NativeCatalogSliceWindow (data extent)
open NativeNumericFormation (wordsAt)
open NativePublishTerminalCatalog (Entry)
open NativeAnchorKeyCompare (endpoint)

def measureOne := Cmd.set 18 (reg 18+Expr.load (reg 10+6*reg 17+5))
def measureLoop := Cmd.whileLt (reg 17) (reg 12) (Cmd.seq measureOne (incr 17))
def measure := Cmd.seq (cmds [.set 17 0,.set 18 0]) measureLoop
def place := cmds [.store (reg 14) (reg 10),.store (reg 14+1) (reg 12),.store (reg 14+2) (reg 18),
  .store (reg 14+3) (reg 15),.store (reg 16) (reg 14)]
def program := Cmd.seq measure place

structure Input (back : Bool) (R row ref vec owner : ℕ) (xs : List Slice) (s : NatState) : Prop where
  vectorLo : 128 ≤ vec
  vectorHi : vec+6*xs.length < R
  rowLo : 128 ≤ row
  rowHi : row+4 < R
  refLo : 128 ≤ ref
  refHi : ref < R
  ownerHi : owner < R
  separate : (vec+6*xs.length ≤ row ∨ row+4 ≤ vec) ∧ (ref < row ∨ row+4 ≤ ref) ∧
    (ref < vec ∨ vec+6*xs.length ≤ ref)
  extentFit : extent xs < R
  slices : ∀x∈xs,endpoint back x.doc.word.length x.start x.size
  stored : wordsAt s.mem vec (data xs)
  regs : s.mem 10=vec ∧ s.mem 12=xs.length ∧ s.mem 14=row ∧ s.mem 15=owner ∧ s.mem 16=ref

def Spec : Prop :=
  (∀ (back : Bool) (R row ref vec owner : ℕ) (xs : List Slice) (s : NatState),Input back R row ref vec owner xs s →
    let entry : Entry := ⟨⟨row,vec,xs⟩,owner⟩
    ∃ d,BEval R program s (3*xs.length+8) d ∧ wordsAt d.mem row (entry.descriptor back) ∧
      d.mem ref=row ∧ wordsAt d.mem vec (data xs) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠17 → j≠18 → j≠ref → (j < row ∨ row+4 ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePublishErrataPayload


