-- Prove2me | Definitions.hex_88.hex_0f.Def_DynApproxIdx_Main_NativeErrataPushChildren
-- name    : DynApproxIdx_Main_NativeErrataPushChildren
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:40:52.45784+00:00
-- url     : https://prove2.me/theorems/880f45d6-8dbc-512c-93bc-a0f3af115a74
-- title:
--   Push the prepared child array onto the recursive stack in order
-- statement:
--   The linear native loop reads the actual child records in reverse array order. The pending stack then presents them in the exact requested forward order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9a.hex_d6.Def_DynApproxIdx_Main_NativeErrataLastChild

namespace DynApproxIdx.Main.NativeErrataPushChildren
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeErrataTaskStackIO (slot layout push)
open NativeErrataResidentTaskStack (Resident descriptor Stored)

def program := Cmd.whileLt 0 (reg 60) (.seq NativeErrataLastChild.program push)

def QueueAt (queue : ℕ) (s : NatState) (children : List Resident) : Prop :=
  ∀ (i : ℕ) (x : Resident),children[i]?=some x → wordsAt s.mem (slot queue i) (descriptor x).words

def Spec : Prop :=
  (∀ (R base queue frame : ℕ) (children stack : List Resident) (s : NatState),
    128 ≤ base → 128 ≤ queue → slot queue children.length < R → slot base (children.length+stack.length) < R → frame < R →
    (slot base (children.length+stack.length) ≤ queue ∨ slot queue children.length ≤ base) →
    layout base stack.length frame s → s.mem 58=queue → s.mem 60=children.length →
    QueueAt queue s children → Stored base s stack → (∀x∈children,∀v∈(descriptor x).words,v < R) →
    ∃ d,BEval R program s (21*children.length+1) d ∧ layout base (children++stack).length frame d ∧
      Stored base d (children++stack) ∧ d.mem 60=0 ∧ d.mem 58=queue ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < slot base stack.length ∨ slot base (children.length+stack.length) ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataPushChildren


