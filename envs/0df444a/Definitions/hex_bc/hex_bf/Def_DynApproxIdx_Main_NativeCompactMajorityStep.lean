-- Prove2me | Definitions.hex_bc.hex_bf.Def_DynApproxIdx_Main_NativeCompactMajorityStep
-- name    : DynApproxIdx_Main_NativeCompactMajorityStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:43:30.919134+00:00
-- url     : https://prove2.me/theorems/bcbffb02-2485-5052-8adb-91722f9b4163
-- title:
--   Execute one compact majority-reference step
-- statement:
--   The RAM reads the absolute common prefix and physical median, finds both prefix bounds if a further character is available, and selects exactly the abstract majority child.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e6.hex_fe.Def_DynApproxIdx_Main_NativeMajorityChoose

namespace DynApproxIdx.Main.NativeCompactMajorityStep
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value put)
open NativeLexCatalogOrder (Key)
open CompactMajorityReference

def medianLength := Expr.load (Expr.load (value 16)+2)
def threshold := put 14 (value 26+1)
def march (back : Bool) := Cmd.ifLt (value 26) medianLength
  (.seq threshold (.seq (NativeLexPrefixBands.program back) NativeMajorityChoose.choose)) NativeMajorityChoose.stop
def program (back : Bool) := Cmd.seq (NativeMajorityEndpoints.program back) (march back)

def rawKeys (back : Bool) (ys : List Key) := (ys.map (Key.text back)).toArray

def State (g : ℕ) (v : Window) (running : Bool) := NativeMajorityChoose.State g v running

def result (keys : Array ErrataDivergence.Word) (v : Window) (x : Branch) : Window :=
  x.next.getD ⟨v.lo,v.hi,v.offset+x.common⟩

def Held (g h q j : ℕ) := NativeMajorityEndpoints.StableAddr g h q j ∧
  j≠g+14 ∧ NativeLexPrefixBands.StableAddr g h q j ∧ NativeMajorityChoose.Held g j

structure Input (back : Bool) (σ g h q table pieces depth allowance : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y m : Key)
    (ys : List Key) (v : Window) (I : NatState→Prop) (s : NatState) : Prop where
  endpoints : NativeMajorityEndpoints.Input back σ g h q table pieces depth name inv x y v s
  running : State g v true s
  valid : AbsoluteMajorityWindow.Valid (rawKeys back ys) v
  ordered : AbsoluteMajorityWindow.sorted (rawKeys back ys)
  first : x.text back=AbsoluteMajorityWindow.raw (rawKeys back ys) v.lo
  last : y.text back=AbsoluteMajorityWindow.raw (rawKeys back ys) (v.hi-1)
  mid : ys[AbsoluteMajorityWindow.median v]?=some m
  descriptor : 128 ≤ m.descriptor ∧ m.descriptor+3 < cap σ
  medianRef : s.mem (table+AbsoluteMajorityWindow.median v)=m.descriptor
  medianSize : s.mem (m.descriptor+2)=(m.text back).length
  medianFit : (m.text back).length < cap σ
  keepState : ∀j∈([6,g+20,g+21,g+22,g+28,table+AbsoluteMajorityWindow.median v,m.descriptor+2]:List ℕ),
    NativeMajorityEndpoints.StableAddr g h q j
  bands : ∀ u, State g v true u →
    AbsoluteMajorityWindow.common (rawKeys back ys) v < (m.text back).length →
    u.mem (g+26)=AbsoluteMajorityWindow.common (rawKeys back ys) v →
    u.mem (g+16)=table+AbsoluteMajorityWindow.median v → u.mem (g+17)=table →
    (∀j,NativeMajorityEndpoints.StableAddr g h q j → u.mem j=s.mem j) →
    NativeLexPrefixBands.Input back σ g h q (table+AbsoluteMajorityWindow.median v) table pieces depth
      (AbsoluteMajorityWindow.common (rawKeys back ys) v+1) allowance v.lo v.hi
      name inv m ys I (u.put (g+14) (AbsoluteMajorityWindow.common (rawKeys back ys) v+1))
  retained : ∀u,I u → State g v true u ∧ u.mem (g+26)=AbsoluteMajorityWindow.common (rawKeys back ys) v

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table pieces depth allowance : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y m : Key)
    (ys : List Key) (v : Window) (I : NatState→Prop) (s : NatState),
    Input back σ g h q table pieces depth allowance name inv x y m ys v I s →
    let keys:=rawKeys back ys
    let step:=CompactMajorityReference.branch keys v
    ∃ (cost : ℕ) (d : NatState),cost ≤ 41+(pieces+4)*(x.slices.length+y.slices.length)+(allowance+6)*step.probes ∧
      BEval (cap σ) (program back) s cost d ∧ State g (result keys v step) step.next.isSome d ∧
      d.input=s.input ∧ d.output=s.output ∧ (∀j,Held g h q j → d.mem j=s.mem j) ∧
      ∀ w,step.next=some w → AbsoluteMajorityWindow.Valid keys w ∧ amount w < amount v) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativeCompactMajorityStep


