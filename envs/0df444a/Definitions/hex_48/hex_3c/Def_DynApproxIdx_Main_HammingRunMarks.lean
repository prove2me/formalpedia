-- Prove2me | Definitions.hex_48.hex_3c.Def_DynApproxIdx_Main_HammingRunMarks
-- name    : DynApproxIdx_Main_HammingRunMarks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:16:07.652818+00:00
-- url     : https://prove2.me/theorems/483ce8ba-82f7-58e2-8479-60186faa4d46
-- title:
--   Marked pairs and single-coordinate run splits for Hamming occurrences
-- statement:
--   Real Hamming anchors have one common offset in the pattern and the text occurrence. The raw correspondences, both projected dominating token sets, and unmarked coverage are all grounded in those positions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.19, original lines 1632–1643; uses Lemmata 7.2 and 7.5. Fixed local run-neighborhood formulation with a verified native query-pattern partition.

import Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext

namespace DynApproxIdx.Main

/-- Common marked tokens in a Hamming occurrence have the same relative right endpoint. -/
def HammingMarkEnds (P X A : List ℕ) (PL TL : List ParseSymbol) (z : ℕ × ℕ) :=
  ∃ (x : ParseSymbol) (p q : ℕ), z.1<p ∧ p ≤ P.length ∧ z.2<q ∧ q ≤ X.length ∧
    PL[fragmentOwner PL z.1]?=some x ∧ TL[fragmentOwner TL (A.length+z.2)]?=some x ∧
    (fragmentSpelling (PL.take (fragmentOwner PL z.1+1))).length=p ∧
    (fragmentSpelling (TL.take (fragmentOwner TL (A.length+z.2)+1))).length=A.length+q ∧
    p=q

/-- The synchronized endpoint on two eligible runs is the same cut in both strings. -/
def HammingRunSplit (P X A : List ℕ) (PL TL : List ParseSymbol) (PS TS : Finset ℕ) (alpha : ℕ) : Prop :=
  ∃ (pi ti p q : ℕ) (sym : ParseSymbol), pi∈PS ∧ ti∈TS ∧ pi∈patternSplitNodes PL alpha ∧
    RunBoundaryAnchor TL ti alpha ∧ PL[pi]?=some sym ∧ TL[ti]?=some sym ∧
    (fragmentSpelling (PL.take (pi+1))).length=p ∧
    (fragmentSpelling (TL.take (ti+1))).length=A.length+q ∧
    0<p ∧ p ≤ P.length ∧ 0<q ∧ q ≤ X.length ∧
    p=q

/-- Both projections and coverage budgets of the fixed Hamming marks. -/
def HammingDominatingMarks (P X A : List ℕ) (p t : List ParseSymbol) (PS TS : Finset ℕ)
    (M : Finset (ℕ × ℕ)) (beta : ℕ) : Prop :=
  M.Nonempty ∧ PS=M.image (fun z => fragmentOwner p z.1) ∧ TS=M.image (fun z => fragmentOwner t (A.length+z.2)) ∧
  (∀ z∈M, HammingMarkEnds P X A p t z) ∧ (∀ u∈M, ∀ z∈M, u.1 ≤ z.1 → u.2 ≤ z.2) ∧
  ((fragmentHat p 0 P.length) \ PS).card ≤ beta ∧ ((fragmentHat t A.length X.length) \ TS).card ≤ beta

end DynApproxIdx.Main


