-- Prove2me | Definitions.hex_2f.hex_80.Def_DynApproxIdx_Main_NativeErrataRoutingNode
-- name    : DynApproxIdx_Main_NativeErrataRoutingNode
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:35:30.983201+00:00
-- url     : https://prove2.me/theorems/2f80cbfc-d1b2-5c81-8816-3b77a5abe3ed
-- title:
--   Build one weighted routing node from its serialized bucket interval
-- statement:
--   The RAM reads the interval's actual cumulative weights, finds the weighted median, and emits the header in the format consumed by the route procedure. It generates both child intervals and their exact addresses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Static errata terminal catalogs and weighted group routing.

import Definitions.hex_6e.hex_da.Def_DynApproxIdx_Main_NativeErrataWeightSplit
import Definitions.hex_8b.hex_31.Def_DynApproxIdx_Main_NativeErrataRouting

namespace DynApproxIdx.Main.NativeErrataRoutingNode
open RangeTree.RAM WeightedGroups NativeNumericFormation NativeErrataWeightSplit SignatureArena
open RangeTree.RAM.Expr (reg)

structure Task where
  low : ℕ
  count : ℕ
  node : ℕ

def Task.words (t : Task) := [t.low,t.count,t.node]
def Task.endAt (t : Task) := t.node+8*t.count+4
def Task.left (t : Task) (i : ℕ) : Task := ⟨t.low,i-t.low,t.node+4⟩
def Task.right (t : Task) (i : ℕ) : Task := ⟨i+1,t.low+t.count-(i+1),(t.left i).endAt⟩
def Task.header (t : Task) (i key : ℕ) := [1,key,(t.left i).node,(t.right i).node]

def atBucket (i : Expr) (j : ℕ) := reg 3+3*i+.lit j
def firstBoundary := Expr.load (atBucket (reg 10) 1)
def lastBucket := reg 10+reg 11-1
def lastBoundary := Expr.load (atBucket lastBucket 1)+.load (atBucket lastBucket 2)
def midpoint := reg 7+(reg 8-reg 7)/2
def prepare := cmds [.set 7 firstBoundary,.set 8 lastBoundary,.set 4 midpoint,.set 60 (reg 10),.set 61 (reg 11)]
def headerExprs : List Expr := [1,reg 14,reg 15,reg 16]
def childrenExprs : List Expr := [reg 10,reg 60-reg 10,reg 15,reg 60+1,reg 10+reg 11-(reg 60+1),reg 16]
def publish := cmds [.set 14 (.load (atBucket (reg 60) 0)),.set 15 (reg 12+4),.set 16 (reg 15+8*(reg 60-reg 10)+4),
  emitFields 12 0 headerExprs,emitFields 13 0 childrenExprs,.set 13 (reg 13+6)]
def live := Cmd.seq prepare (.seq NativeErrataWeightSplit.program publish)
def empty := emitFields 12 0 [0,0,0,0]
def step := Cmd.ifLt (reg 11) 1 empty live

def input (table push : ℕ) (t : Task) (s : NatState) :=
  s.mem 3=table ∧ s.mem 10=t.low ∧ s.mem 11=t.count ∧ s.mem 12=t.node ∧ s.mem 13=push

def outside (base size i : ℕ) := i < base ∨ base+size ≤ i

def Fit (R table start push : ℕ) (bs : List Item) (t : Task) : Prop :=
  128 ≤ table ∧ table+3*bs.length < R ∧ prefixWeight start bs bs.length < R ∧ 128 ≤ t.node ∧ t.endAt < R ∧ 128 ≤ push ∧ push+6 < R ∧
  t.low+t.count ≤ bs.length ∧ (∀ b∈bs,b.1 < R ∧ 0 < b.2) ∧
  (table+3*bs.length ≤ t.node ∨ t.node+4 ≤ table) ∧ (table+3*bs.length ≤ push ∨ push+6 ≤ table) ∧
  (t.node+4 ≤ push ∨ push+6 ≤ t.node)

def Result (start push : ℕ) (bs : List Item) (t : Task) (s d : NatState) :=
  let massLeft:=prefixWeight start bs t.low
  let massRight:=prefixWeight start bs (t.low+t.count)
  let pivot:=massLeft+(massRight-massLeft)/2
  s.input=d.input ∧ s.output=d.output ∧ d.mem 3=s.mem 3 ∧ d.mem 9=s.mem 9 ∧
  if t.count=0 then d.mem 13=push ∧ wordsAt d.mem t.node [0,0,0,0] ∧
    ∀j,128 ≤ j → outside t.node 4 j → d.mem j=s.mem j
  else ∃ (i : ℕ) (hi : i < bs.length), t.low ≤ i ∧ i < t.low+t.count ∧
    prefixWeight start bs i ≤ pivot ∧ pivot < prefixWeight start bs (i+1) ∧
    d.mem 13=push+6 ∧ wordsAt d.mem t.node (t.header i bs[i].1) ∧ wordsAt d.mem push ((t.left i).words++(t.right i).words) ∧
    ∀j,128 ≤ j → outside t.node 4 j → outside push 6 j → d.mem j=s.mem j

def Spec := (∀ (σ table start push : ℕ) (bs : List Item) (t : Task) (s : NatState),
  Fit (cap σ) table start push bs t → input table push t s → wordsAt s.mem table (NativeErrataBuckets.records start bs) →
  ∃ (cost : ℕ) (d : NatState),cost  ≤  21+8*Nat.clog 2 (t.count+1) ∧ BEval (cap σ) step s cost d ∧ Result start push bs t s d) ∧ step.room
end DynApproxIdx.Main.NativeErrataRoutingNode


