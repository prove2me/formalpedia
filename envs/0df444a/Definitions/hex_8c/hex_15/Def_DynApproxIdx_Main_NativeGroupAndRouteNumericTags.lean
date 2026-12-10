-- Prove2me | Definitions.hex_8c.hex_15.Def_DynApproxIdx_Main_NativeGroupAndRouteNumericTags
-- name    : DynApproxIdx_Main_NativeGroupAndRouteNumericTags
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:44:49.044774+00:00
-- url     : https://prove2.me/theorems/8c15f46c-eaf9-5a92-af54-ea8131fcb79c
-- title:
--   Build a physical weighted routing tree from sorted numeric tags
-- statement:
--   The RAM groups the tag array, derives its actual bucket count from the output cursor, and initializes the weighted routing builder with the resulting array.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_5a.hex_1e.Def_DynApproxIdx_Main_NativeGroupNumericTags
import Definitions.hex_52.hex_d2.Def_DynApproxIdx_Main_NativeErrataRoutingBuild

namespace DynApproxIdx.Main.NativeGroupAndRouteNumericTags
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def start := cmds [.set 11 ((reg 3-reg 40)/3),.set 3 (reg 40),.set 9 (reg 41),.set 12 (reg 42)]
def program := Cmd.seq NativeGroupNumericTags.program (.seq start NativeErrataRoutingBuild.full)

def bucketWords (n : ℕ) := 3*n
def queueWords (n : ℕ) := 6*n+9
def nodeWords (n : ℕ) := 8*n+4
def apart (a len b width : ℕ) := a+len ≤ b ∨ b+width ≤ a

structure Input (σ g src dst queue node : ℕ) (xs : List ℕ) (s : NatState) : Prop where
  group : NativeGroupNumericTags.Input (cap σ) g src dst xs s
  queueLow : 128 ≤ queue
  queueHigh : queue+queueWords xs.length < cap σ
  nodeLow : 128 ≤ node
  nodeHigh : node+nodeWords xs.length < cap σ
  tableQueue : apart dst (bucketWords xs.length) queue (queueWords xs.length)
  tableNode : apart dst (bucketWords xs.length) node (nodeWords xs.length)
  nodeQueue : apart node (nodeWords xs.length) queue (queueWords xs.length)
  bucketReg : s.mem 40=dst
  queueReg : s.mem 41=queue
  nodeReg : s.mem 42=node

def work (size : ℕ) := 13+15*size+(26+8*Nat.clog 2 (size+1))*(2*size+1)

def Spec : Prop :=
  (∀ (σ g src dst queue node : ℕ) (xs : List ℕ) (s : NatState),
    xs.Pairwise (· ≤ ·) → Input σ g src dst queue node xs s →
    let bs:=NativeGroupNumericTags.buckets xs
    ∃ (cost : ℕ) (d : NatState),cost ≤ work xs.length ∧ BEval (cap σ) program s cost d ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=xs ∧
      wordsAt d.mem dst (NativeErrataBuckets.records src bs) ∧
      wordsAt d.mem node (NativeErrataRouting.image node (NativeErrataRoutingBuild.target bs)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → (j < dst ∨ dst+bucketWords xs.length ≤ j) →
        (j < queue ∨ queue+queueWords xs.length ≤ j) → (j < node ∨ node+nodeWords xs.length ≤ j) → d.mem j=s.mem j) ∧
  program.room
end DynApproxIdx.Main.NativeGroupAndRouteNumericTags


