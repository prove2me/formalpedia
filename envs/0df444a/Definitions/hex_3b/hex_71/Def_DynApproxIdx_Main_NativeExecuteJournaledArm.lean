-- Prove2me | Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeExecuteJournaledArm
-- name    : DynApproxIdx_Main_NativeExecuteJournaledArm
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:46:09.278318+00:00
-- url     : https://prove2.me/theorems/3b71c309-071f-555a-8bcb-a8c673e64b9e
-- title:
--   Execute a substring arm without losing the query journal cursor
-- statement:
--   A bounded word-RAM command preserves the current journal end across native substring compression. It returns the same semantic fringe, vocabulary, and descriptor bounds while using two additional register instructions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Physical substring recompression and query-side cache lifetime.

import Definitions.hex_12.hex_62.Def_DynApproxIdx_Main_NativePrepareSerializedSidePlan

namespace DynApproxIdx.Main.NativeExecuteJournaledArm
open RangeTree.RAM NativeNumericBatch NativeNumericFormation NativeSubstringArmExecution NativeSubstringCompression
open RangeTree.RAM.Expr (reg)

def save := Cmd.set 18 (reg 60)
def reload := Cmd.set 60 (reg 18)
def program (mode : Pass) := Cmd.seq save (.seq (NativeSubstringArmExecution.program mode) reload)

def touched : Finset ℕ := insert 18 (insert 60 changed)

def Spec := (∀ (R topLog : ℕ) (a : Invocation) (s : NatState),
  a.ready R s → s.mem 60=topLog → topLog<R →
  ∃ (cost words : ℕ) (d : NatState) (L : List ParseSymbol),
    cost≤budget a.job.N a.job.n+23 ∧ words≤wordCharge a.job.N*a.job.n ∧
    BEval R (program a.job.mode) s cost d ∧ a.output R words L d ∧ d.mem 60=topLog ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀i,i∉touched → (i<a.job.top ∨ a.job.top+words ≤ i) →
      (i<d.mem 61 ∨ a.job.last ≤ i) → (i<a.job.plan.dst ∨ a.job.plan.dst+3*a.job.n ≤ i) →
      i≠a.header+3 → i≠a.header+4 → i≠a.header+7 → i≠a.header+8 → d.mem i=s.mem i)) ∧ ∀mode,(program mode).room
end DynApproxIdx.Main.NativeExecuteJournaledArm


