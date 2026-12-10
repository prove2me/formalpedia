-- Prove2me | Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeErrataSymbolTags
-- name    : DynApproxIdx_Main_NativeErrataSymbolTags
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:47:45.993376+00:00
-- url     : https://prove2.me/theorems/3b715dc1-f969-5476-95d1-4131be1fbc09
-- title:
--   Materialize the symbol tags for a whole ordered catalog group
-- statement:
--   The RAM writes exactly one symbol tag at each rank in the group. The result can feed the existing numeric sorting and routing pipeline.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6b.hex_58.Def_DynApproxIdx_Main_NativeErrataSymbolTagStep

namespace DynApproxIdx.Main.NativeErrataSymbolTags
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativeNumericFormation (wordsAt)

def iteration (back : Bool) := Cmd.seq (NativeErrataSymbolTagStep.program back) (incr 14)
def loop (back : Bool) := Cmd.whileLt (reg 14) (reg 9) (iteration back)
def program (back : Bool) := Cmd.seq (.set 14 0) (loop back)
def scratch := insert 14 NativeErrataSymbolTagStep.scratch
def Frame (tmp dest parts count : ℕ) (s d : NatState) : Prop :=
  ∀ j,j∉scratch → (j < tmp ∨ tmp+6*parts ≤ j) → (j < dest ∨ dest+count ≤ j) → d.mem j=s.mem j

structure Input (back : Bool) (R q ordered table tmp dest depth height parts : ℕ) (keys : List Key) (s : NatState) : Prop where
  tmpLo : 128 ≤ tmp
  destLo : 128 ≤ dest
  destHi : dest+keys.length < R
  tmpHi : tmp+6*parts < R
  qTmp : q ≤ tmp
  qDest : q ≤ dest
  apart : tmp+6*parts ≤ dest ∨ dest+keys.length ≤ tmp
  sizeReg : s.mem 9=keys.length
  rows : ∀ i x,keys[i]?=some x → ∃ id,
    x.slices.length ≤ parts ∧ ordered+i < q ∧ table+id < q ∧ x.descriptor+3 ≤ q ∧
    NativeErrataSymbolTagStep.Input back R q ordered table tmp dest i id depth height x (s.put 14 i)

def values (back : Bool) (depth : ℕ) (keys : List Key) := keys.map (NativeErrataSymbolTagStep.tag back depth)

def Spec : Prop :=
  (∀ (back : Bool) (R q ordered table tmp dest depth height parts : ℕ) (keys : List Key) (s : NatState),
    Input back R q ordered table tmp dest depth height parts keys s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ (15*parts+4*height+22)*keys.length+2 ∧ BEval R (program back) s cost d ∧
      wordsAt d.mem dest (values back depth keys) ∧ d.mem 14=keys.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Frame tmp dest parts keys.length s d) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataSymbolTags


