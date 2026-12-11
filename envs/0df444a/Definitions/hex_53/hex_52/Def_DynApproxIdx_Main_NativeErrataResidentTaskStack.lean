-- Prove2me | Definitions.hex_53.hex_52.Def_DynApproxIdx_Main_NativeErrataResidentTaskStack
-- name    : DynApproxIdx_Main_NativeErrataResidentTaskStack
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:53.652918+00:00
-- url     : https://prove2.me/theorems/5352db79-9b11-5248-90c8-1333cf6cefc8
-- title:
--   Bind native stack slots to their logical catalog tasks
-- statement:
--   A physical pop reads exactly the most recent task and preserves all earlier entries. Push appends the stored descriptor while preserving the previous stack.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7b.hex_98.Def_DynApproxIdx_Main_NativeErrataTaskStackIO

namespace DynApproxIdx.Main.NativeErrataResidentTaskStack
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataCatalogTasks (Task)
open NativeErrataTaskStackIO (Job ofTask fields layout slot pop push)

structure Resident where
  task : Task
  table : ℕ

def descriptor (x : Resident) := ofTask x.table x.task

def Stored (base : ℕ) (s : NatState) (stack : List Resident) : Prop :=
  ∀ (i : ℕ) (x : Resident),stack.reverse[i]?=some x → wordsAt s.mem (slot base i) (descriptor x).words

def Spec : Prop :=
  (∀ (R base frame : ℕ) (top : Resident) (stack : List Resident) (s : NatState),
    layout base (top::stack).length frame s → 128 ≤ base → slot base (top::stack).length < R → frame < R →
    Stored base s (top::stack) → (∀v∈(descriptor top).words,v < R) →
    ∃ d,BEval R pop s 10 d ∧ layout base stack.length frame d ∧ fields.map d.mem=(descriptor top).words ∧
      Stored base d stack ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → d.mem j=s.mem j) ∧
  ∀ (R base frame : ℕ) (top : Resident) (stack : List Resident) (s : NatState),
    layout base stack.length frame s → 128 ≤ base → slot base (top::stack).length < R → frame < R →
    Stored base s stack → fields.map s.mem=(descriptor top).words → (∀v∈(descriptor top).words,v < R) →
    ∃ d,BEval R push s 10 d ∧ layout base (top::stack).length frame d ∧ Stored base d (top::stack) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → (j < slot base stack.length ∨ slot base (top::stack).length ≤ j) →
      d.mem j=s.mem j
end DynApproxIdx.Main.NativeErrataResidentTaskStack


