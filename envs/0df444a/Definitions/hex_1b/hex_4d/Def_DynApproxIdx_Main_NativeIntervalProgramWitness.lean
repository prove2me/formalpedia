-- Prove2me | Definitions.hex_1b.hex_4d.Def_DynApproxIdx_Main_NativeIntervalProgramWitness
-- name    : DynApproxIdx_Main_NativeIntervalProgramWitness
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T00:09:16.089915+00:00
-- url     : https://prove2.me/theorems/1b4dbb09-2dd4-5eb8-8095-d8a110393dc6
-- title:
--   Physical interval lookup with an extractable witness source
-- statement:
--   Under the valid directory, seed catalog, and query input required by the fixed-scale interval lookup, running its Word-RAM program yields the same bounded-cost decision result. Whenever the program reports a hit, that result is traceable to either an in-range stored seed or an in-range nearby split candidate accepted by the direct matcher. The lemma connects the physical decision procedure to the witness-source semantics needed for one-occurrence queries.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9, pp. 46–48 (PDF pp. 48–50).

import Definitions.hex_51.hex_bf.Def_DynApproxIdx_Main_NativeIntervalAnswerWitness

namespace DynApproxIdx.Main.NativeIntervalProgramWitness
open RangeTree.RAM
open NativeIntervalLookup NativeIntervalAnswerWitness

/-- Running the physical interval program preserves its decision guarantee and, on
a positive result, identifies a source witness for that result. -/
def Spec : Prop :=
  ∀ (σ : ℕ) (a : Query) (s : RangeTree.RAM.NatState),
    a.valid (cap σ) → Context a (cap σ) s → s.mem 50=a.lo → s.mem 51=a.hi →
    ∃ (n : ℕ) (d : RangeTree.RAM.NatState),
      n ≤ a.work ∧ BEval (cap σ) program s n d ∧
      (d.mem 22=1 → Candidate a)
end DynApproxIdx.Main.NativeIntervalProgramWitness


