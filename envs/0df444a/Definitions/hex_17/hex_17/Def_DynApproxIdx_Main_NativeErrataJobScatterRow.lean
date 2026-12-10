-- Prove2me | Definitions.hex_17.hex_17.Def_DynApproxIdx_Main_NativeErrataJobScatterRow
-- name    : DynApproxIdx_Main_NativeErrataJobScatterRow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:37:59.535656+00:00
-- url     : https://prove2.me/theorems/1717f668-7ef1-5ce4-87a3-ea3d396a978e
-- title:
--   Put one logged routing task at its physical preorder position
-- statement:
--   The RAM reads one queue triple and writes it at the slot computed from the actual node address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_2f.hex_bd.Def_DynApproxIdx_Main_NativeErrataSubtreeRanks

namespace DynApproxIdx.Main.NativeErrataJobScatterRow
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataRoutingBuild (Job data)
open NativeNumericFormation (wordsAt)

def load := NativeErrataSubtreeRanks.load
def position (root : ℕ) (x : Job) := (x.1.node-root)/4
def address := reg 43+3*((reg 12-reg 44)/4)
def record := cmds [.set 13 address,.store (reg 13) (reg 10),.store (reg 13+1) (reg 11),.store (reg 13+2) (reg 12)]
def program := Cmd.seq load record
def scratch := ([9,10,11,12,13] : List ℕ).toFinset

structure Input (R queue dest root i : ℕ) (log : List Job) (x : Job) (s : NatState) : Prop where
  queueLo : 128 ≤ queue
  queueHi : queue+3*log.length < R
  dstLo : 128 ≤ dest
  dstHi : dest+3*(position root x)+3 < R
  rootHi : root < R
  fields : x.1.low < R ∧ x.1.count < R ∧ x.1.node < R
  row : log[i]?=some x
  queueAt : wordsAt s.mem queue (data log)
  registers : s.mem 40=queue ∧ s.mem 41=i ∧ s.mem 43=dest ∧ s.mem 44=root

def Spec : Prop :=
  (∀ (R queue dest root i : ℕ) (log : List Job) (x : Job) (s : NatState),Input R queue dest root i log x s →
    let p:=dest+3*(position root x)
    ∃ d,BEval R program s 8 d ∧ wordsAt d.mem p x.1.words ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → (j < p ∨ p+3 ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataJobScatterRow


