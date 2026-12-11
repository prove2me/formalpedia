-- Prove2me | Definitions.hex_0e.hex_e5.Def_DynApproxIdx_Main_NativeBindWholeParseTree
-- name    : DynApproxIdx_Main_NativeBindWholeParseTree
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:51:42.153789+00:00
-- url     : https://prove2.me/theorems/0ee54e11-90d5-566d-95db-1dc84256b03c
-- title:
--   Bind the actual named rows for a fresh complete parse layer
-- statement:
--   The native command retains the temporary dictionary pointer, selects the real output descriptor span, and prepares a fresh tree with the configured measured companion and job plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_ff.hex_38.Def_DynApproxIdx_Main_NativeCompiledParseEdit

namespace DynApproxIdx.Main.NativeBindWholeParseTree
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open FixedScaleController (setAll)

def registers : List ℕ := [46,48,49,59]
def localArgs := [(57,reg 59),(58,reg 61),(44,(0 : Expr)),(45,(0 : Expr)),(47,(0 : Expr))]
def program := Cmd.seq (NativeErrataCallFrame.save 4 [50]) (.seq (setAll localArgs) (NativeErrataCallFrame.restore 0 registers))

def Spec : Prop :=
  (∀ (R frame q endAt dict bit C depth jobs : ℕ) (s : NatState),
    128 ≤ frame → frame+5 < R → s.mem 63=frame → s.mem 50=dict → s.mem 59=endAt → s.mem 61=q →
    (∀v∈[q,endAt,dict,bit,C,depth,jobs],v < R) → wordsAt s.mem frame [bit,C,depth,jobs] →
    ∃ d,BEval R program s 10 d ∧ d.mem 63=frame ∧ d.mem (frame+4)=dict ∧
      d.mem 57=endAt ∧ d.mem 58=q ∧ d.mem 44=0 ∧ d.mem 45=0 ∧ d.mem 47=0 ∧
      d.mem 46=bit ∧ d.mem 48=C ∧ d.mem 49=depth ∧ d.mem 59=jobs ∧ d.mem 6=s.mem 6 ∧
      d.input=s.input ∧ d.output=s.output ∧ (∀j,128 ≤ j → j≠frame+4 → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeBindWholeParseTree


