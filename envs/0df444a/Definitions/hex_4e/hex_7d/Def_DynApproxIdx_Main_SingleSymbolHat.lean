-- Prove2me | Definitions.hex_4e.hex_7d.Def_DynApproxIdx_Main_SingleSymbolHat
-- name    : DynApproxIdx_Main_SingleSymbolHat
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:36:23.759486+00:00
-- url     : https://prove2.me/theorems/4e7ddf52-e6fa-56ca-b704-f3d56b8ef421
-- title:
--   Actual run boundaries, synchronized stiffener splits, and the single-symbol hat condition
-- statement:
--   Nearness to either actual end of a maximal token run, the resulting synchronized optimal edit split, and the precise single-symbol prefix, suffix, and following-symbol condition on an occurrence hat.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14 and Claim 7.17, pp. 38–39, original lines 1556–1577. The single-dominating-symbol boundary dichotomy in the full parse.

import Definitions.hex_94.hex_9a.Def_DynApproxIdx_Main_AlignedStiffenerMarks

namespace DynApproxIdx.Main

/-- The selected token is among the first `radius+1` nodes of its actual
maximal equal-symbol run in the full parse layer. -/
def NearRunStart (s : List ParseSymbol) (i radius : ℕ) : Prop :=
  ∃ e, e ≤ i ∧ i ≤ e+radius ∧ s[e]?≠none ∧ (e=0 ∨ s[e-1]?≠s[e]?) ∧
    ∀ z, e ≤ z → z ≤ i → s[z]?=s[i]?

def RunBoundaryAnchor (s : List ParseSymbol) (i radius : ℕ) : Prop :=
  NearRunStart s i radius ∨ NearRunEnd s i radius

/-- The queried text window at the selected level is followed by the same
symbol. The window either has only this symbol, or it has at least `alpha`
positions and both its first and last `alpha` positions have this symbol. -/
def SingleSymbolHatEnds (s : List ParseSymbol) (base n alpha : ℕ) (x : ParseSymbol) : Prop :=
  let first := fragmentOwner s base
  let last := fragmentOwner s (base+(n-1))
  s[last+1]?=some x ∧ ((∀ i, first ≤ i → i ≤ last → s[i]?=some x) ∨
    (alpha ≤ last-first+1 ∧ ∀ j<alpha, s[first+j]?=some x ∧ s[last-j]?=some x))

open PMEdits.Main

/-- A common exact split on two dominating nodes, with a prescribed pattern
candidate and a near-boundary run anchor in the full text layer. -/
def StiffenerRunSplit (P X A : List ℕ) (PL TL : List ParseSymbol) (PS TS : Finset ℕ) (alpha : ℕ) : Prop :=
  ∃ (pi ti p q : ℕ) (sym : ParseSymbol), pi∈PS ∧ ti∈TS ∧ pi∈patternSplitNodes PL alpha ∧
    RunBoundaryAnchor TL ti alpha ∧ PL[pi]?=some sym ∧ TL[ti]?=some sym ∧
    (fragmentSpelling (PL.take (pi+1))).length=p ∧
    (fragmentSpelling (TL.take (ti+1))).length=A.length+q ∧
    0<p ∧ p ≤ P.length ∧ 0<q ∧ q ≤ X.length ∧
    ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X

end DynApproxIdx.Main


