-- Prove2me | Definitions.hex_60.hex_fc.Def_DynApproxIdx_Main_NativeErrataChildQueues
-- name    : DynApproxIdx_Main_NativeErrataChildQueues
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:42:36.248157+00:00
-- url     : https://prove2.me/theorems/60fc7232-7d5c-5033-b493-b70235c2e830
-- title:
--   Push multiple physical errata child queues
-- statement:
--   The machine pushes each saved child queue while retaining all future queue data and the earlier stack.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_88.hex_0f.Def_DynApproxIdx_Main_NativeErrataPushChildren

namespace DynApproxIdx.Main.NativeErrataChildQueues
open RangeTree.RAM NativeNumericFormation
open NativeErrataPushChildren (QueueAt)
open NativeErrataTaskStackIO (slot layout)
open NativeErrataResidentTaskStack (Resident Stored descriptor)

structure Queue where
  offset : ℕ
  base : ℕ
  children : List Resident

def total (qs : List Queue) := (qs.map (fun q=>q.children.length)).sum
def step (off : ℕ) := Cmd.seq (NativeErrataCallFrame.restore off [58,60]) NativeErrataPushChildren.program
def program : List ℕ→Cmd
  | [] => .skip
  | o::os => .seq (step o) (program os)
def finalOrder (qs : List Queue) (initial : List Resident) := qs.reverse.flatMap Queue.children++initial

def Valid (R frame base slots : ℕ) (s : NatState) (q : Queue) : Prop :=
  128 ≤ q.base ∧ slot q.base q.children.length < R ∧
  (slot base slots ≤ q.base ∨ slot q.base q.children.length ≤ base) ∧
  frame+q.offset+2 < R ∧
  ((frame+q.offset+2 ≤ base ∨ slot base slots ≤ frame+q.offset)) ∧
  wordsAt s.mem (frame+q.offset) [q.base,q.children.length] ∧ QueueAt q.base s q.children ∧
  ∀ x∈q.children,∀v∈(descriptor x).words,v < R

def Spec : Prop :=
  (∀ (R frame base : ℕ) (qs : List Queue) (stack : List Resident) (s : NatState),
    128 ≤ frame → frame < R → 128 ≤ base → slot base (total qs+stack.length) < R →
    layout base stack.length frame s → Stored base s stack → (∀ q∈qs,Valid R frame base (total qs+stack.length) s q) →
    ∃ d,BEval R (program (qs.map Queue.offset)) s ((qs.map (fun q=>21*q.children.length+3)).sum) d ∧
      layout base (finalOrder qs stack).length frame d ∧ Stored base d (finalOrder qs stack) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < slot base stack.length ∨ slot base (total qs+stack.length) ≤ j) → d.mem j=s.mem j) ∧
  ∀ offsets,(program offsets).room
end DynApproxIdx.Main.NativeErrataChildQueues


