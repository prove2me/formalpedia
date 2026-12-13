-- Prove2me | Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput
-- name    : DynApproxIdx_Main_NativeDrainPatternInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T15:32:40.59158+00:00
-- url     : https://prove2.me/theorems/fd41bfb7-1ed7-538b-be3c-7df0dbc7b52e
-- title:
--   Stream an oversized query pattern without heap storage
-- statement:
--   A fixed word-RAM routine consumes a query pattern from the input tape without copying it into heap memory. Given a pattern whose words fit the RAM and whose length fits the address range, it consumes exactly the pattern, preserves all heap cells outside its control registers, and uses 3 times the pattern length plus two steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Word-RAM query input handling for the fixed-scale approximate text index.

import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput

namespace DynApproxIdx.Main.NativeDrainPatternInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Consume one input symbol and advance the input cursor, without storing the symbol. -/
def step := Cmd.seq (.read 61) (incr 62)
def loop := Cmd.whileLt (reg 62) (reg 0) step
def program := Cmd.seq (.set 62 0) loop

def scratch : List ℕ := [0,61,62]

/-- Reading a query that is known to have no occurrence need not reserve heap cells for it. -/
def Spec : Prop :=
  (∀ (R : ℕ) (P tail : List ℕ) (s : NatState),
    64<R → P.length < R → s.mem 0=P.length → s.input=P++tail →
    (∀j,j∈P → j<R) →
    ∃ d, BEval R program s (3*P.length+2) d ∧ d.mem 62=P.length ∧
      d.input=tail ∧ d.output=s.output ∧
      ∀j,j∉scratch → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeDrainPatternInput


