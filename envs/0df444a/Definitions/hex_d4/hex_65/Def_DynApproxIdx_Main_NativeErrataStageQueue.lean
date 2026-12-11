-- Prove2me | Definitions.hex_d4.hex_65.Def_DynApproxIdx_Main_NativeErrataStageQueue
-- name    : DynApproxIdx_Main_NativeErrataStageQueue
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:31.357606+00:00
-- url     : https://prove2.me/theorems/d465f61a-81d2-5dc0-a30c-f77b85aad44c
-- title:
--   Select a physical child staging queue and persist its count
-- statement:
--   The command copies the chosen task descriptor and queue state into the active caller fields. It saves the count back after the child producer returns.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeErrataStageQueue
open RangeTree.RAM
open NativeNumericFormation (wordsAt)

def registers : List ℕ := [53,54,55,56,57,58]
def select (offset : ℕ) := Cmd.seq (NativeErrataCallFrame.restore offset registers) (NativeErrataCallFrame.save 46 registers)
def finish (offset : ℕ) := Cmd.seq (NativeErrataCallFrame.restore 51 [58]) (NativeErrataCallFrame.save (offset+5) [58])
def program (offset : ℕ) (body : Cmd) := Cmd.seq (select offset) (.seq body (finish offset))

def Selection (frame : ℕ) (s d : NatState) : Prop :=
  ∀ j,j∉registers → (j < frame+46 ∨ frame+52 ≤ j) → d.mem j=s.mem j

def Finished (frame offset : ℕ) (s d : NatState) : Prop :=
  ∀ j,j≠58 → j≠frame+offset+5 → d.mem j=s.mem j

def Spec : Prop :=
  (∀ (R frame offset : ℕ) (xs : List ℕ) (s : NatState),
    128 ≤ frame → frame+offset+6 < R → frame+52 < R → s.mem 63=frame →
    xs.length=6 → (∀v∈xs,v < R) → wordsAt s.mem (frame+offset) xs →
    ∃ (d : NatState),BEval R (select offset) s 12 d ∧ d.mem 63=frame ∧ wordsAt d.mem (frame+46) xs ∧
      d.input=s.input ∧ d.output=s.output ∧ Selection frame s d) ∧
  (∀ (R frame offset count : ℕ) (s : NatState),
    128 ≤ frame → frame+offset+6 < R → frame+52 < R → s.mem 63=frame →
    count<R → s.mem (frame+51)=count →
    ∃ (d : NatState),BEval R (finish offset) s 2 d ∧ d.mem 63=frame ∧ d.mem (frame+offset+5)=count ∧
      d.input=s.input ∧ d.output=s.output ∧ Finished frame offset s d) ∧
  ∀ offset body,body.room → (program offset body).room
end DynApproxIdx.Main.NativeErrataStageQueue


