-- Prove2me | Definitions.hex_9a.hex_d6.Def_DynApproxIdx_Main_NativeErrataLastChild
-- name    : DynApproxIdx_Main_NativeErrataLastChild
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:15.974874+00:00
-- url     : https://prove2.me/theorems/9ad67c47-5f26-5a40-ae59-dd7f8a2dac3f
-- title:
--   Read the last unpushed child descriptor from the real task array
-- statement:
--   Decrements the child cursor and reads the exact six-word task record while preserving the original stack controls.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_53.hex_52.Def_DynApproxIdx_Main_NativeErrataResidentTaskStack

namespace DynApproxIdx.Main.NativeErrataLastChild
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeErrataTaskStackIO (Job slot fields)

def select := cmds [.set 60 (reg 60-1),.set 62 (reg 63),.set 63 (reg 58+6*reg 60)]
def recover := Cmd.set 63 (reg 62)
def program := Cmd.seq select (.seq (NativeErrataCallFrame.restore 0 fields) recover)
def scratch := ([47,48,49,50,51,52,60,62] : List ℕ).toFinset

def Spec : Prop :=
  (∀ (R queue n frame : ℕ) (x : Job) (s : NatState),
    128 ≤ queue → slot queue (n+1) < R → frame < R →
    s.mem 58=queue → s.mem 60=n+1 → s.mem 63=frame →
    wordsAt s.mem (slot queue n) x.words → (∀ v∈x.words,v < R) →
    ∃ d,BEval R program s 10 d ∧ d.mem 60=n ∧ d.mem 63=frame ∧ fields.map d.mem=x.words ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j∉scratch → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataLastChild


