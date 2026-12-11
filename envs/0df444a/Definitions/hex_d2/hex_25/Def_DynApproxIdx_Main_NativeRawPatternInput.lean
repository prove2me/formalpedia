-- Prove2me | Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput
-- name    : DynApproxIdx_Main_NativeRawPatternInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:49:00.524001+00:00
-- url     : https://prove2.me/theorems/d225b0ab-1d09-5832-b118-cdb93d2236e9
-- title:
--   Read the actual length-bounded raw query pattern
-- statement:
--   The RAM reads the supplied pattern words into their physical array and preserves the remaining operation stream and the surrounding heap.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_12.hex_92.Def_DynApproxIdx_Main_NativeRawSnapshot

namespace DynApproxIdx.Main.NativeRawPatternInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def step := Cmd.seq (.read 61) (.seq (.store (reg 16+reg 62) (reg 61)) (incr 62))
def loop := Cmd.whileLt (reg 62) (reg 0) step
def program := Cmd.seq (.set 62 0) loop

def preserves (base n j : ℕ) := j≠61 ∧ j≠62 ∧ (j < base ∨ base+n≤j)

def Spec : Prop :=
  (∀ (R base : ℕ) (P tail : List ℕ) (s : NatState),128 ≤ base → base+P.length<R →
    s.mem 16=base → s.mem 0=P.length → s.input=P++tail → (∀j∈P,j<R) →
    ∃ d,BEval R program s (4*P.length+2) d ∧ wordsAt d.mem base P ∧ d.mem 62=P.length ∧
      d.input=tail ∧ d.output=s.output ∧ (∀j,preserves base P.length j → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeRawPatternInput


