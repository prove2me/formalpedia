-- Prove2me | Definitions.hex_ad.hex_e0.Def_DynApproxIdx_Main_NativeErrataFamilyQueueSetup
-- name    : DynApproxIdx_Main_NativeErrataFamilyQueueSetup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:52:43.359421+00:00
-- url     : https://prove2.me/theorems/ade0d926-0c96-5187-8b41-a2d636975ecb
-- title:
--   Initialize all physical staging queues of an errata family
-- statement:
--   The constructor reads the active task controls and fills the five designated queues with their task templates and a zero population.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a1.hex_97.Def_DynApproxIdx_Main_NativeErrataLayerRootHeader
import Definitions.hex_60.hex_fc.Def_DynApproxIdx_Main_NativeErrataChildQueues

namespace DynApproxIdx.Main.NativeErrataFamilyQueueSetup
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def registers : List ℕ := [47,48,49,50,58,57]
def write (p : ℕ×ℕ) := Cmd.seq (NativeErrataCallFrame.restore p.1 [58]) (NativeErrataCallFrame.save p.2 registers)
def writes : List (ℕ×ℕ)→Cmd
  | [] => .skip
  | p::ps => .seq (write p) (writes ps)

def same : ℕ×ℕ := (99,64)
def lower : List (ℕ×ℕ) := [(100,70),(101,76),(102,82),(103,88)]
def all := same::lower
def offsets : List ℕ := all.map fun p=>p.2+4

def sameControls := cmds [.set 50 (reg 50-1),.set 57 0]
def lowerControls := cmds [.set 47 0,.set 50 (reg 49),.set 49 0]
def program := Cmd.seq sameControls (.seq (write same) (.seq lowerControls (writes lower)))
def scratch : List ℕ := [47,49,50,57,58]

def outside (frame j : ℕ) := j < frame+64 ∨ frame+94 ≤ j

def Ready (frame k l m : ℕ) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 47=1 ∧ u.mem 48=k ∧ u.mem 49=l ∧ u.mem 50=m+1

def Stored (frame k l m : ℕ) (queueAt : ℕ→ℕ) (v : NatState) : Prop :=
  wordsAt v.mem (frame+same.2) [1,k,l,m,queueAt same.1,0] ∧
  ∀p∈lower,wordsAt v.mem (frame+p.2) [0,k,0,l,queueAt p.1,0]

def Spec : Prop :=
  (∀ (R frame k l m : ℕ) (queueAt : ℕ→ℕ) (s : NatState),128 ≤ frame → frame+104<R →
    k<R → l<R → m+1<R → Ready frame k l m s →
    (∀p∈all,queueAt p.1<R ∧ s.mem (frame+p.1)=queueAt p.1) →
    ∃ d,BEval R program s 40 d ∧ d.mem 63=frame ∧ Stored frame k l m queueAt d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉scratch → outside frame j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataFamilyQueueSetup


