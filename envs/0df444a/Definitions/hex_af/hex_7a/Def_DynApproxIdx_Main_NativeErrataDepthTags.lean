-- Prove2me | Definitions.hex_af.hex_7a.Def_DynApproxIdx_Main_NativeErrataDepthTags
-- name    : DynApproxIdx_Main_NativeErrataDepthTags
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:47:44.116834+00:00
-- url     : https://prove2.me/theorems/af7a6c75-e2b5-547b-a19e-eb463a76306f
-- title:
--   Emit divergence tags for the whole compact catalog
-- statement:
--   The RAM enumerates the real catalog ranks and materializes their divergence depths against the retained majority reference in a contiguous numeric array.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_24.hex_59.Def_DynApproxIdx_Main_NativeErrataDepthTag

namespace DynApproxIdx.Main.NativeErrataDepthTags
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value saved)
open NativeLexCatalogOrder (Key writes)
open NativeNumericFormation (wordsAt)

def iteration (back : Bool) := Cmd.seq (NativeErrataDepthTag.program back) (incr 62)
def loop (back : Bool) := Cmd.whileLt (reg 62) (value 25) (iteration back)
def program (back : Bool) := Cmd.seq (.set 62 0) (loop back)

def Held (g h q dest n j : ℕ) := saved g h q j ∧ j∉writes g ∧ j≠60 ∧ j≠61 ∧ j≠62 ∧
  (j < dest ∨ dest+n ≤ j)

structure Input (back : Bool) (σ g h q table dest ref len pieces depth parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) (s : NatState) : Prop where
  low : 128 ≤ g
  room : g+32 < cap σ
  sizeFit : ys.length < cap σ
  destLow : 128 ≤ dest
  core : I s
  stable : ∀ s d,I s → (∀j,Held g h q dest ys.length j → d.mem j=s.mem j) → I d
  config : ∀s,I s → s.mem 6=g ∧ s.mem (g+25)=ys.length
  tagPreserved : ∀j,j < ys.length → saved g h q (dest+j) ∧ dest+j ∉ writes g
  decode : ∀s,I s → ∀i y,ys[i]?=some y → s.mem 62=i →
    NativeErrataDepthTag.Input back σ g h q table dest ref i len pieces depth name inv x y s ∧
    x.slices.length+y.slices.length≤parts

def work (size pieces parts : ℕ) := 2+(26+(pieces+4)*parts)*size

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table dest ref len pieces depth parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) (s : NatState),
    Input back σ g h q table dest ref len pieces depth parts name inv x ys I s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ work ys.length pieces parts ∧ BEval (cap σ) (program back) s cost d ∧
      wordsAt d.mem dest (ys.map (NativeErrataDepthTag.tag back x len)) ∧ I d ∧ d.mem 62=ys.length ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,Held g h q dest ys.length j → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataDepthTags


