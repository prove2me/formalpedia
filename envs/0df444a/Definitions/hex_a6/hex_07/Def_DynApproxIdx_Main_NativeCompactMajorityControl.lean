-- Prove2me | Definitions.hex_a6.hex_07.Def_DynApproxIdx_Main_NativeCompactMajorityControl
-- name    : DynApproxIdx_Main_NativeCompactMajorityControl
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:44:53.537418+00:00
-- url     : https://prove2.me/theorems/a60715fe-f845-5af8-ae85-888dd2527059
-- title:
--   Find the compact majority reference on the word RAM
-- statement:
--   The RAM follows the strict-majority windows to termination and returns a row and absolute prefix length representing the exact majority reference.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_bc.hex_bf.Def_DynApproxIdx_Main_NativeCompactMajorityStep

namespace DynApproxIdx.Main.NativeCompactMajorityControl
open RangeTree.RAM
open NativeRopePrefix (value put)
open NativeLexCatalogOrder (Key)
open NativeCompactMajorityStep (State rawKeys Held)
open CompactMajorityReference

def init := cmds [put 20 0,put 21 (value 25),put 22 0,put 28 0]
def loop (back : Bool) := Cmd.whileLt 0 (value 28) (NativeCompactMajorityStep.program back)
def program (back : Bool) := Cmd.seq init (.ifLt 0 (value 25) (.seq (put 28 1) (loop back)) .skip)
def visitCost (pieces parts : ℕ) := 42+(pieces+4)*parts
def work (size pieces parts allowance : ℕ) :=
  7+visitCost pieces parts*size+(allowance+6)*(size*(1+2*Nat.clog 2 (size+1)))

structure Input (back : Bool) (σ g h q table pieces depth allowance parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (ys : List Key) (I : NatState→Prop) (s : NatState) : Prop where
  low : 128 ≤ g
  room : g+30 < cap σ
  sizeFit : ys.length < cap σ
  base : s.mem 6=g
  size : s.mem (g+25)=ys.length
  sorted : AbsoluteMajorityWindow.sorted (rawKeys back ys)
  core : I s
  stable : ∀ s d,I s → (∀j,Held g h q j → d.mem j=s.mem j) → I d
  decoded : ∀ v u,I u → State g v true u → AbsoluteMajorityWindow.Valid (rawKeys back ys) v →
    ∃ (x y m : Key) (J : NatState→Prop),
    NativeCompactMajorityStep.Input back σ g h q table pieces depth allowance name inv x y m ys v J u ∧
    x.slices.length+y.slices.length ≤ parts

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table pieces depth allowance parts : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (ys : List Key) (I : NatState→Prop) (s : NatState),
    Input back σ g h q table pieces depth allowance parts name inv ys I s →
    let keys:=rawKeys back ys
    let r:=CompactMajorityReference.find keys ys.length ⟨0,ys.length,0⟩
    ∃ (cost : ℕ) (d : NatState),cost ≤ work ys.length pieces parts allowance ∧ BEval (cap σ) (program back) s cost d ∧
      d.mem (g+20)=r.1.1 ∧ d.mem (g+22)=r.1.2 ∧ d.mem (g+28)=0 ∧
      (keys[d.mem (g+20)]?.getD []).take (d.mem (g+22))=MajorityReference.heavy keys.toList ∧
      (0 < ys.length → d.mem (g+20) < ys.length) ∧ I d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,Held g h q j → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeCompactMajorityControl


