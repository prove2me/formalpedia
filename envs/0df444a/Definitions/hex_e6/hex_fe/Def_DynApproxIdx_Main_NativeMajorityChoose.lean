-- Prove2me | Definitions.hex_e6.hex_fe.Def_DynApproxIdx_Main_NativeMajorityChoose
-- name    : DynApproxIdx_Main_NativeMajorityChoose
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:41:44.133253+00:00
-- url     : https://prove2.me/theorems/e6fe2a47-d072-5fc6-9a92-0def89c45278
-- title:
--   Commit the majority child or finish at the common prefix
-- statement:
--   The RAM uses its two computed bounds to descend only for a strict majority. Otherwise it records the retained prefix and stops.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_43.hex_82.Def_DynApproxIdx_Main_NativeMajorityEndpoints
import Definitions.hex_e2.hex_3e.Def_DynApproxIdx_Main_NativeLexPrefixBands

namespace DynApproxIdx.Main.NativeMajorityChoose
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value put)
open CompactMajorityReference

def stop := cmds [put 22 (value 26),put 28 0]
def descend := cmds [put 20 (value 27),put 21 (reg 60),put 22 (value 26+1)]
def choose := Cmd.ifLt (value 21-value 20) (2*(reg 60-value 27)) descend stop

def Held (g j : ℕ) := j≠g+20 ∧ j≠g+21 ∧ j≠g+22 ∧ j≠g+28

def State (g : ℕ) (v : Window) (running : Bool) (s : NatState) : Prop :=
  s.mem 6=g ∧ s.mem (g+20)=v.lo ∧ s.mem (g+21)=v.hi ∧ s.mem (g+22)=v.offset ∧
  s.mem (g+28)=(if running then 1 else 0)

def Spec : Prop :=
  (∀ (R g d : ℕ) (v : Window) (s : NatState),
    128 ≤ g → g+30 < R → d < R → State g v true s → s.mem (g+26)=d →
    ∃ t,BEval R stop s 2 t ∧ State g ⟨v.lo,v.hi,d⟩ false t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,Held g j → t.mem j=s.mem j) ∧
  (∀ (R g d lo hi : ℕ) (v : Window) (s : NatState),
    128 ≤ g → g+30 < R → d+1 < R → v.hi < R → lo < R → hi < R → v.lo ≤ v.hi →
    State g v true s → s.mem (g+26)=d → s.mem (g+27)=lo → s.mem 60=hi →
    let go:=decide (amount v < 2*(hi-lo))
    let out:=if go then ⟨lo,hi,d+1⟩ else ⟨v.lo,v.hi,d⟩
    ∃ (cost : ℕ) (t : NatState),cost ≤ 4 ∧ BEval R choose s cost t ∧ State g out go t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,Held g j → t.mem j=s.mem j) ∧
  stop.room ∧ choose.room

end DynApproxIdx.Main.NativeMajorityChoose


