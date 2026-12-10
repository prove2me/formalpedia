-- Prove2me | Definitions.hex_e2.hex_3e.Def_DynApproxIdx_Main_NativeLexPrefixBands
-- name    : DynApproxIdx_Main_NativeLexPrefixBands
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:33.363873+00:00
-- url     : https://prove2.me/theorems/e23e09df-b185-5aff-af19-cd641193e778
-- title:
--   Find both physical bounds of a compact catalog prefix
-- statement:
--   The RAM computes the nonstrict and strict bounds in one interval, preserving the first bound while it searches for the second.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a4.hex_c8.Def_DynApproxIdx_Main_NativeLexPrefixBisect

namespace DynApproxIdx.Main.NativeLexPrefixBands
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value put)
open NativeLexCatalogOrder (Key)
open NativeLexPrefixBisect (Layout kept test)

def initBand (strict : Bool) :=
  cmds [put 15 (.lit (if strict then 0 else 1)),.set 60 (value 20),.set 61 (value 21-value 20)]
def saveLower := put 27 (reg 60)
def program (back : Bool) :=
  cmds [initBand false,NativeLexPrefixBisect.program back,saveLower,initBand true,NativeLexPrefixBisect.program back]

def StableAddr (g h q j : ℕ) := kept g h q j ∧ j≠g+15 ∧ j≠g+27

def initial (strict : Bool) (g lo hi : ℕ) (s : NatState) : NatState :=
  (((s.put (g+15) (if strict then 0 else 1)).put 60 lo).put 61 (hi-lo))

def selection (back strict : Bool) (x : Key) (ys : List Key) (n lo hi : ℕ) :=
  TerminalPrefixSearch.seek (Nat.clog 2 (hi-lo+1)) lo (hi-lo) (test back strict x ys n)

/-- Both searches reuse the physical interval and reference registers. The higher
search additionally protects the stored lower rank. -/
structure Input (back : Bool) (σ g h q left table bound depth n allowance lo hi : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) (s : NatState) : Prop where
  core : I s
  room : g+28 < cap σ
  lowerLayout : Layout back false σ g h q left table bound depth n allowance name inv x ys
    (fun d=>I d ∧ d.mem (g+15)=1)
  upperLayout : ∀ low,Layout back true σ g h q left table bound depth n allowance name inv x ys
    (fun d=>I d ∧ d.mem (g+15)=0 ∧ d.mem (g+27)=low)
  lowerStable : NativeTerminalBisect.Stable (fun d=>I d ∧ d.mem (g+15)=1)
  upperStable : ∀ low,NativeTerminalBisect.Stable (fun d=>I d ∧ d.mem (g+15)=0 ∧ d.mem (g+27)=low)
  stable : ∀ s d,I s → (∀j,StableAddr g h q j → d.mem j=s.mem j) → I d
  bounds : lo≤hi ∧ hi≤ys.length
  config : ∀d,I d → d.mem 6=g ∧ d.mem (g+20)=lo ∧ d.mem (g+21)=hi
  lowerSize : (selection back false x ys n lo hi).1 < cap σ

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q left table bound depth n allowance lo hi : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x : Key) (ys : List Key) (I : NatState→Prop) (s : NatState),
    Input back σ g h q left table bound depth n allowance lo hi name inv x ys I s →
    let a:=selection back false x ys n lo hi
    let b:=selection back true x ys n lo hi
    ∃ (cost : ℕ) (d : NatState),cost ≤ 9+(allowance+6)*(a.2.length+b.2.length) ∧ BEval (cap σ) (program back) s cost d ∧
      I d ∧ d.mem (g+27)=a.1 ∧ d.mem 60=b.1 ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,StableAddr g h q j → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeLexPrefixBands


