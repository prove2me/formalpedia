-- Prove2me | Definitions.hex_94.hex_9a.Def_DynApproxIdx_Main_AlignedStiffenerMarks
-- name    : DynApproxIdx_Main_AlignedStiffenerMarks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:30:05.086927+00:00
-- url     : https://prove2.me/theorems/949ad814-71f6-53cc-8085-f3a3bd20e9c4
-- title:
--   Ordered matched offsets and proximity to the right end of a maximal run
-- statement:
--   Synchronized original-letter positions in the two ordered lists of intact exact blocks, along with a bound on the number of tokens between a selected node and the actual right end of its maximal symbol run and the optimal endpoint property.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14 and Claim 7.16, pp. 37–39, original lines 1501–1516 and 1530–1555. The full distinct-dominating-symbol branch, including distinct symbols in different aligned stiffeners.

import Definitions.hex_8d.hex_7c.Def_DynApproxIdx_Main_DominatingOffsets

namespace DynApproxIdx.Main

/-- Corresponding original-letter positions in the two strings, restricted to
canonical dominating pieces of the aligned exact blocks. The positions are
relative to the queried occurrence, before adding its exterior text offset. -/
def alignedStiffenerMarks (P : List ℕ) (ops : List FragmentPass) (v : ℕ)
    (J T : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (Finset.range J.length).biUnion (fun i =>
    let p := J.getD i (0,0)
    let t := T.getD i (0,0)
    (blockDominatingOffsets P ops v p).image (fun d => (p.1+d,t.1+d)))

/-- The selected token lies within this distance of the right boundary of
its own maximal run in the full parse layer. -/
def NearRunEnd (s : List ParseSymbol) (i radius : ℕ) : Prop :=
  ∃ e, i ≤ e ∧ e ≤ i+radius ∧ e∈layerRunEnds s ∧
    ∀ z, i ≤ z → z ≤ e → s[z]?=s[i]?

open PMEdits.Main

/-- The synchronized source letters lie in equally labelled tokens; the actual
right endpoints of those tokens split the total edit cost optimally. -/
def AlignedMarkEnds (P X A : List ℕ) (PL TL : List ParseSymbol) (z : ℕ × ℕ) :=
  ∃ (x : ParseSymbol) (p q : ℕ), z.1<p ∧ p ≤ P.length ∧ z.2<q ∧ q ≤ X.length ∧
    PL[fragmentOwner PL z.1]?=some x ∧ TL[fragmentOwner TL (A.length+z.2)]?=some x ∧
    (fragmentSpelling (PL.take (fragmentOwner PL z.1+1))).length=p ∧
    (fragmentSpelling (TL.take (fragmentOwner TL (A.length+z.2)+1))).length=A.length+q ∧
    ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X

end DynApproxIdx.Main


