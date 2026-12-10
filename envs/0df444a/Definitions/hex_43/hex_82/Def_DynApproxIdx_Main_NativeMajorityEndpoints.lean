-- Prove2me | Definitions.hex_43.hex_82.Def_DynApproxIdx_Main_NativeMajorityEndpoints
-- name    : DynApproxIdx_Main_NativeMajorityEndpoints
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:37:24.178888+00:00
-- url     : https://prove2.me/theorems/43821283-f190-56e1-aa3f-90c20cd6d315
-- title:
--   Read the endpoint LCP and median reference for a compact majority window
-- statement:
--   The RAM calls the compact key comparator on the current endpoints and stores the resulting absolute common length and center-row address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_83.hex_68.Def_DynApproxIdx_Main_AbsoluteMajorityWindow
import Definitions.hex_a4.hex_c8.Def_DynApproxIdx_Main_NativeLexPrefixBisect

namespace DynApproxIdx.Main.NativeMajorityEndpoints
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value put saved)
open NativeLexCatalogOrder (Key writes)
open CompactMajorityReference

def leftRef := value 24+value 20
def rightRef := value 24+(value 21-1)
def centerRef := value 24+(value 20+(value 21-value 20)/2)
def first := cmds [.set 60 leftRef,.set 61 rightRef]
def finish := cmds [put 26 (reg 23),put 16 centerRef,put 17 (value 24)]
def program (back : Bool) := Cmd.seq first (.seq (NativeLexCatalogOrder.program back) finish)

def loaded (table : ℕ) (v : Window) (s : NatState) : NatState :=
  (s.put 60 (table+v.lo)).put 61 (table+(v.hi-1))

def StableAddr (g h q j : ℕ) :=
  saved g h q j ∧ j ∉ writes g ∧ j≠60 ∧ j≠61 ∧ j≠g+16 ∧ j≠g+17 ∧ j≠g+26

structure Input (back : Bool) (σ g h q table pieces depth : ℕ)
    (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y : Key) (v : Window) (s : NatState) : Prop where
  low : 128 ≤ g
  room : g+30 < cap σ
  tableFit : table+v.hi < cap σ
  positive : v.lo < v.hi
  config : s.mem 6=g ∧ s.mem (g+24)=table ∧ s.mem (g+20)=v.lo ∧ s.mem (g+21)=v.hi
  held : ∀j∈([6,g+20,g+21,g+24]:List ℕ),saved g h q j
  keys : NativeLexCatalogOrder.Input back (cap σ) g (table+v.lo) (table+(v.hi-1)) x y (loaded table v s)
  work : NativeLexCatalogOrder.WorkLayout back σ g h q pieces depth name inv x y (loaded table v s)

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q table pieces depth : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (x y : Key) (v : Window) (s : NatState),Input back σ g h q table pieces depth name inv x y v s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 26+(pieces+4)*(x.slices.length+y.slices.length) ∧ BEval (cap σ) (program back) s cost d ∧
      d.mem (g+26)=ErrataDivergence.lcp (x.text back) (y.text back) ∧ d.mem (g+16)=table+AbsoluteMajorityWindow.median v ∧
      d.mem (g+17)=table ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,StableAddr g h q j → d.mem j=s.mem j) ∧ ∀back,(program back).room

end DynApproxIdx.Main.NativeMajorityEndpoints


