-- Prove2me | Definitions.hex_24.hex_59.Def_DynApproxIdx_Main_NativeErrataDepthTag
-- name    : DynApproxIdx_Main_NativeErrataDepthTag
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:46:18.119997+00:00
-- url     : https://prove2.me/theorems/2459b52e-d051-5faf-811e-dcbeefee988a
-- title:
--   Emit one divergence tag against the retained compact majority prefix
-- statement:
--   The RAM reads the reference row and current row, obtains their full common-prefix length, and clips it at the retained reference length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a6.hex_07.Def_DynApproxIdx_Main_NativeCompactMajorityControl

namespace DynApproxIdx.Main.NativeErrataDepthTag
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value saved)
open NativeLexCatalogOrder (Key writes)
open NativeFragmentSplit (emin)

def prepare := cmds [.set 60 (value 24+value 20),.set 61 (value 24+reg 62)]
def record := Cmd.store (value 30+reg 62) (emin (reg 23) (value 22))
def program (back : Bool) := Cmd.seq prepare (.seq (NativeLexCatalogOrder.program back) record)
def loaded (table ref i : ℕ) (s : NatState) : NatState := (s.put 60 (table+ref)).put 61 (table+i)

def tag (back : Bool) (ref : Key) (keep : ℕ) (x : Key) :=
  ErrataDivergence.lcp ((ref.text back).take keep) (x.text back)

def Preserved (g h q target j : ℕ) := saved g h q j ∧ j∉writes g ∧ j≠60 ∧ j≠61 ∧ j≠target

structure Input (back : Bool) (σ g h q table dest ref i len pieces depth : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y : Key) (s : NatState) : Prop where
  low : 128 ≤ g
  room : g+32 < cap σ
  refFit : table+ref < cap σ
  rowFit : table+i < cap σ
  destLow : 128 ≤ dest
  destFit : dest+i < cap σ
  lenFit : len < cap σ
  config : s.mem 6=g ∧ s.mem (g+24)=table ∧ s.mem (g+20)=ref ∧ s.mem (g+22)=len ∧ s.mem (g+30)=dest ∧ s.mem 62=i
  kept : ∀j∈([6,62,g+22,g+30]:List ℕ),saved g h q j
  keys : NativeLexCatalogOrder.Input back (cap σ) g (table+ref) (table+i) x y (loaded table ref i s)
  work : NativeLexCatalogOrder.WorkLayout back σ g h q pieces depth name inv x y (loaded table ref i s)

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table dest ref i len pieces depth : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y : Key) (s : NatState),
    Input back σ g h q table dest ref i len pieces depth name inv x y s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 24+(pieces+4)*(x.slices.length+y.slices.length) ∧ BEval (cap σ) (program back) s cost d ∧
      d.mem (dest+i)=tag back x len y ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,Preserved g h q (dest+i) j → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeErrataDepthTag


