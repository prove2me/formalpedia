-- Prove2me | Definitions.hex_ad.hex_2f.Def_DynApproxIdx_Main_NativeErrataBucketInput
-- name    : DynApproxIdx_Main_NativeErrataBucketInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:58:59.778324+00:00
-- url     : https://prove2.me/theorems/ad2f214d-8332-5621-9316-1d8d911d5b6d
-- title:
--   Recover a rank subarray from the physical weighted bucket table
-- statement:
--   The RAM reads the bucket tag and population and converts its projected-tag address into the corresponding physical rank-bank address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6e.hex_da.Def_DynApproxIdx_Main_NativeErrataWeightSplit

namespace DynApproxIdx.Main.NativeErrataBucketInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open WeightedGroups (Item mass)
open NativeErrataWeightSplit (prefixWeight)

def recordPtr := reg 40+3*reg 41
def field (k : ℕ) := Expr.load (reg 19+Expr.lit k)
def program := cmds [.set 19 recordPtr,.set 11 (field 0),.set 9 (field 2),.set 8 (reg 43+(field 1-reg 42))]
def scratch := ([8,9,11,19] : List ℕ).toFinset

structure Input (R table start bank i : ℕ) (bs : List Item) (ids : List ℕ) (s : NatState) : Prop where
  tableLo : 128 ≤ table
  tableHi : table+3*bs.length < R
  bankLo : 128 ≤ bank
  bankHi : bank+ids.length < R
  range : i < bs.length
  endFit : start+mass bs < R
  keys : ∀ b∈bs,b.1 < R
  massEq : ids.length=mass bs
  rows : wordsAt s.mem table (NativeErrataBuckets.records start bs)
  ranks : wordsAt s.mem bank ids
  regs : s.mem 40=table ∧ s.mem 41=i ∧ s.mem 42=start ∧ s.mem 43=bank

def Spec : Prop :=
  (∀ (R table start bank i : ℕ) (bs : List Item) (ids : List ℕ) (s : NatState),Input R table start bank i bs ids s →
    let entry:=bs[i]!
    let off:=mass (bs.take i)
    let group:=(ids.drop off).take entry.2
    ∃ d,BEval R program s 4 d ∧ d.mem 11=entry.1 ∧ d.mem 9=group.length ∧ d.mem 8=bank+off ∧
      wordsAt d.mem (bank+off) group ∧ group.length=entry.2 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataBucketInput


