-- Prove2me | Definitions.hex_52.hex_84.Def_DynApproxIdx_Main_NativePublishTerminalCatalog
-- name    : DynApproxIdx_Main_NativePublishTerminalCatalog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:14.242656+00:00
-- url     : https://prove2.me/theorems/5284540e-bb99-55b1-ae1e-c92249423cbf
-- title:
--   Serialize sorted catalog references for binary search and posting lists
-- statement:
--   The RAM scans sorted compact references once. It writes each key's vector address and length to the terminal search table and writes its stable owner identifier to the corresponding coordinate in the posting input bank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_a8.hex_37.Def_DynApproxIdx_Main_NativeSortCatalog
import Definitions.hex_b0.hex_87.Def_DynApproxIdx_Main_NativeCatalogLookup
import Definitions.hex_72.hex_a4.Def_DynApproxIdx_Main_AnchorTerminalPostings

namespace DynApproxIdx.Main.NativePublishTerminalCatalog
open RangeTree.RAM NativeNumericFormation NativeLexCatalogOrder AnchorTerminalPostings AnchorCartesianRows
open RangeTree.RAM.Expr (reg)

structure Entry where
  key : Key
  owner : ℕ

def Entry.row (e : Entry) : NativeCatalogLookup.Row := ⟨e.key.vector,e.key.slices⟩
def Entry.descriptor (back : Bool) (e : Entry) := e.key.words back++[e.owner]
def references (xs : List Entry) := xs.map (fun x=>x.key.descriptor)
def index := reg 38+reg 42
def rowPtr := reg 40+2*reg 42
def postingPtr := physical (reg 37) (128+reg 42)
def getField (n : ℕ) := Expr.load (reg 41+.lit n)
def one := cmds [.set 41 (.load index),.set 43 rowPtr,.store (reg 43) (getField 0),.store (reg 43+1) (getField 1),.store postingPtr (getField 3)]
def loop := forUp 42 0 (reg 39) one
def program := Cmd.seq loop (.set 38 (reg 37))

def untouched (b bank dest n j : ℕ) := (j < dest ∨ dest+2*n ≤ j) ∧ ∀i,i < n → j≠axis b bank i

structure Input (back : Bool) (R b bank input dest : ℕ) (xs : List Entry) (s : NatState) : Prop where
  arena : b < R
  bankFit : bank < R
  refs : 128 ≤ input ∧ input+xs.length < R
  keys : 128 ≤ dest ∧ dest+2*xs.length < R
  regBase : s.mem 59=b
  regBank : s.mem 37=bank
  regInput : s.mem 38=input
  regLength : s.mem 39=xs.length
  regDest : s.mem 40=dest
  pointers : wordsAt s.mem input (references xs)
  records : ∀e∈xs,128 ≤ e.key.descriptor ∧ e.key.descriptor+4 < R ∧
    wordsAt s.mem e.key.descriptor (e.descriptor back) ∧ ∀v∈e.descriptor back,v < R
  refsFrame : ∀i,i < xs.length → untouched b bank dest xs.length (input+i)
  descFrame : ∀e∈xs,∀i,i < 4 → untouched b bank dest xs.length (e.key.descriptor+i)
  separate : ∀i,i < xs.length → axis b bank i < dest ∨ dest+2*xs.length ≤ axis b bank i

def Spec := (∀ (back : Bool) (R b bank input dest : ℕ) (xs : List Entry) (s : NatState),Input back R b bank input dest xs s →
    ∃ d,BEval R program s (7*xs.length+3) d ∧ NativeCatalogLookup.rowsAt dest (xs.map Entry.row) d.mem ∧
      catalog d b bank (xs.map Entry.owner) ∧ d.mem 59=b ∧ d.mem 38=bank ∧ d.mem 39=xs.length ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠38 → j≠41 → j≠42 → j≠43 → untouched b bank dest xs.length j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePublishTerminalCatalog


