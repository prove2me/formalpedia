-- Prove2me | Definitions.hex_94.hex_39.Def_DynApproxIdx_Main_NativeFrozenOrdinalEvaluation
-- name    : DynApproxIdx_Main_NativeFrozenOrdinalEvaluation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:35:43.681008+00:00
-- url     : https://prove2.me/theorems/943999b9-ee3b-5f5d-87bf-0fd100307a29
-- title:
--   Evaluate the frozen ordinal read inside a bounded RAM loop
-- statement:
--   The ordinal read has the exact coordinate and live tag under bounded command semantics, including a fitting coordinate and a register-only frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_15.hex_09.Def_DynApproxIdx_Main_NativeReadFrozenOrdinal

namespace DynApproxIdx.Main.NativeFrozenOrdinalEvaluation
open RangeTree.RAM
open MeasuredAnchorRAMLookup (stored encode gapPayload)
open FrozenAnchorCoordinates (Node operations readTree)
open NativeReadFrozenOrdinal (program)

def Spec : Prop :=
  (∀ (R h root rank : ℕ) (node : Node) (s : NatState),
    MeasuredSequence.Good operations h node → stored R s.mem root (encode gapPayload node) →
    s.mem 50=root → s.mem 51=rank → rank < R →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 10*h+5 ∧ BEval R program s cost d ∧
      d.mem 53=(readTree 0 rank node).1.1 ∧ d.mem 53 < R ∧
      d.mem 54=(if (readTree 0 rank node).1.2 then 1 else 0) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ i,i∉([50,51,52,53,54] : List ℕ) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeFrozenOrdinalEvaluation


