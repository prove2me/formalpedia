-- Prove2me | Definitions.hex_5a.hex_1e.Def_DynApproxIdx_Main_NativeGroupNumericTags
-- name    : DynApproxIdx_Main_NativeGroupNumericTags
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:43:24.239988+00:00
-- url     : https://prove2.me/theorems/5a1e102b-4bfb-593f-be58-b0667b88c700
-- title:
--   Convert sorted tags into weighted errata bucket records
-- statement:
--   The RAM reads the contiguous sorted tag array and writes one record containing the tag, first position, and population of each bucket.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_64.hex_61.Def_DynApproxIdx_Main_NativeSortNumericTags
import Definitions.hex_a4.hex_6b.Def_DynApproxIdx_Main_NativeErrataBuckets

namespace DynApproxIdx.Main.NativeGroupNumericTags
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeRopePrefix (value)

def key (x : ErrataBuckets.Entry) := x.1
def entries (xs : List ℕ) : List ErrataBuckets.Entry := xs.map fun k=>(k,[])
def buckets (xs : List ℕ) := ErrataBuckets.weights (ErrataBuckets.gather key (entries xs))

def setup := cmds [.set 0 (reg 18),.set 1 (reg 18+reg 1),.set 3 (value 33)]
def program := Cmd.seq setup NativeErrataBuckets.program

structure Input (R g src dst : ℕ) (xs : List ℕ) (s : NatState) : Prop where
  low : 128 ≤ g
  room : g+34 < R
  sourceLow : 128 ≤ src
  sourceHigh : src+xs.length < R
  destLow : 128 ≤ dst
  destHigh : dst+3*xs.length < R
  separate : src+xs.length ≤ dst ∨ dst+3*xs.length ≤ src
  values : ∀j∈xs,j < R
  source : wordsAt s.mem src xs
  base : s.mem 6=g
  array : s.mem 18=src
  count : s.mem 1=xs.length
  destination : s.mem (g+33)=dst

def scratch := ([0,1,3,4,5,6] : List ℕ).toFinset

def Spec : Prop :=
  (∀ (R g src dst : ℕ) (xs : List ℕ) (s : NatState),xs.Pairwise (· ≤ ·) → Input R g src dst xs s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*xs.length+4 ∧ BEval R program s cost d ∧
      NativeErrataBuckets.Good (buckets xs) ∧ NativeErrataBuckets.tags (buckets xs)=xs ∧ (buckets xs).length ≤ xs.length ∧
      wordsAt d.mem dst (NativeErrataBuckets.records src (buckets xs)) ∧ d.mem 3=dst+3*(buckets xs).length ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → (j < dst ∨ dst+3*(buckets xs).length ≤ j) → d.mem j=s.mem j) ∧
      ∀j,j < 64 → j ∉ scratch → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeGroupNumericTags


