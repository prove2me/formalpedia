-- Prove2me | Definitions.hex_63.hex_06.Def_DynApproxIdx_Main_NativeQueryPatternCutoff
-- name    : DynApproxIdx_Main_NativeQueryPatternCutoff
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T15:54:05.746583+00:00
-- url     : https://prove2.me/theorems/6306b0bd-bc52-530d-a0ea-0ad3a7b60311
-- title:
--   Compute the matchable pattern-length cutoff from the query kind
-- statement:
--   A fixed RAM command decodes the query-kind tag and writes the maximum useful pattern length to a designated register: the text length for either Hamming query, and the text length plus k for either edit query. It preserves all other registers and executes in two steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query-mode decoding for bounded-space fallback input.

import Definitions.hex_fe.hex_52.Def_DynApproxIdx_Main_NativeBoundedPatternStream
import Definitions.hex_37.hex_d1.Def_DynApproxIdx_Main_ShortWindowMatcher

namespace DynApproxIdx.Main.NativeQueryPatternCutoff
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Hamming kinds have encoded values 2 and 3; edit kinds have values 4 and 5. -/
def program := Cmd.ifLt (reg 4) 4 (.set 7 (reg 5)) (.set 7 (reg 5+reg 6))

structure Input (R n k : ℕ) (κ : QKind) (s : NatState) : Prop where
  registers : 64<R ∧ n<R ∧ k<R
  encoded : s.mem 4=2+κ.code ∧ s.mem 5=n ∧ s.mem 6=k

def Spec : Prop :=
  (∀ (R n k : ℕ) (κ : QKind) (s : NatState), Input R n k κ s →
    ∃d, BEval R program s 2 d ∧ d.mem 7=(if ShortWindow.canEdit κ then n+k else n) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠7 → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeQueryPatternCutoff


