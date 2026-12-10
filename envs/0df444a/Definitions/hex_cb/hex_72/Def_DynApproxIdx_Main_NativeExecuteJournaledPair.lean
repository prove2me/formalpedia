-- Prove2me | Definitions.hex_cb.hex_72.Def_DynApproxIdx_Main_NativeExecuteJournaledPair
-- name    : DynApproxIdx_Main_NativeExecuteJournaledPair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:57:10.332511+00:00
-- url     : https://prove2.me/theorems/cb7215c9-6921-52a3-815c-430fd4268a4c
-- title:
--   Compress both fringes while retaining the temporary query journal cursor
-- statement:
--   A bounded word-RAM command runs both serialized compression jobs and preserves the query journal cursor. The exact two output buffers, extended vocabulary, and space reservation agree with the sequential fringe contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Joint compact substring recompression on the random word RAM.

import Definitions.hex_e0.hex_14.Def_DynApproxIdx_Main_NativePrepareBothFringeSides

namespace DynApproxIdx.Main.NativeExecuteJournaledPair
open RangeTree.RAM NumericParsePass NativeNumericFormation NativeNumericBatch NativeSubstringCompression NativeSubstringArmExecution
open NativeSubstringJobPair

def program (mode : Pass) :=
  Cmd.seq NativeExecuteJournaledArm.save (.seq (runBoth mode) NativeExecuteJournaledArm.reload)

def Spec := (∀ (R topLog : ℕ) (b : Batch) (s : NatState),
  b.ready R s → s.mem 60=topLog → topLog<R →
  ∃ (cost wl wr start : ℕ) (u d : NatState) (L L' : List ParseSymbol),
    let f:=b.left
    let next:=advance b.right (pack f.job.t f.job.rows).2 L (f.job.top+wl) start
    cost≤budget b.N f.job.n+budget b.N b.right.job.n+48 ∧ wl+wr≤wordCharge b.N*b.n ∧
    BEval R (program f.job.mode) s cost d ∧ f.output R wl L u ∧ start=u.mem 61 ∧
    next.output R wr L' d ∧ d.mem (f.header+9)=start ∧ d.mem (f.header+10)=f.job.rows.length ∧
    wordsAt d.mem start (named f.job.w f.job.t f.job.rows) ∧ d.mem 60=topLog ∧
    d.input=s.input ∧ d.output=s.output ∧
    ∀i,i∉insert 62 NativeExecuteJournaledArm.touched → (i<f.job.top ∨ f.job.top+(wl+wr) ≤ i) →
      (i<f.job.plan.dst ∨ f.job.last ≤ i) → (i<f.header+3 ∨ f.header+11 ≤ i) → d.mem i=s.mem i) ∧ ∀mode,(program mode).room
end DynApproxIdx.Main.NativeExecuteJournaledPair


