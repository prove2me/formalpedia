-- Prove2me | Definitions.hex_51.hex_bf.Def_DynApproxIdx_Main_NativeIntervalAnswerWitness
-- name    : DynApproxIdx_Main_NativeIntervalAnswerWitness
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T00:02:57.941705+00:00
-- url     : https://prove2.me/theorems/51bfbbf2-3c30-516f-a2d1-bdde51e0c839
-- title:
--   Extracting a witness source from a positive indexed interval lookup
-- statement:
--   A fixed-scale approximate lookup tests two kinds of candidate starts in a query interval: globally stored seeds and local positions near split anchors. If its Boolean answer is positive, then at least one of these sources witnesses the positive decision: either a stored seed lies in the interval, or a nearby split candidate lies in the interval and passes the direct approximate matcher. This lemma isolates the source information needed to turn a decision result into a one-occurrence answer.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9, pp. 46–48 (PDF pp. 48–50).

import Definitions.hex_48.hex_71.Def_DynApproxIdx_Main_NativeIntervalLookup

namespace DynApproxIdx.Main.NativeIntervalAnswerWitness
open NativeIntervalLookup

/-- A positive interval lookup identifies its source: either a stored seed in the
queried interval or a nearby split candidate accepted by the direct matcher. -/
def Candidate (a : Query) : Prop :=
  (∃ x ∈ a.catalog.seeds.toList, a.lo ≤ x ∧ x ≤ a.hi) ∨
  (∃ x ∈ ReportingIntervals.nearby a.catalog.cuts a.catalog.edges a.k a.lo a.hi,
    a.lo ≤ x ∧ x ≤ a.hi ∧
      NativeDirectCandidate.verdict a.kind a.P a.T a.k x = true)

def Spec : Prop := ∀ a : Query, a.answer = true → Candidate a
end DynApproxIdx.Main.NativeIntervalAnswerWitness


