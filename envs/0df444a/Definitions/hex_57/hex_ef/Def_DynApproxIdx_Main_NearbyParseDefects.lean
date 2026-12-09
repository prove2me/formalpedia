-- Prove2me | Definitions.hex_57.hex_ef.Def_DynApproxIdx_Main_NearbyParseDefects
-- name    : DynApproxIdx_Main_NearbyParseDefects
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:59:28.549973+00:00
-- url     : https://prove2.me/theorems/57efc4eb-68c2-5c23-97c0-45a8c1bf9284
-- title:
--   Ordered dominating marks and geometrically nearby physical parse defects
-- statement:
--   The ordered dominating marks and complement counts of a fixed witness; physical defect nodes possessing exact raw coordinates in the two real parse layers and overlapping after the 12kq expansion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, pp. 39–40, original lines 1577–1586 and 1595–1597. The far case of an actual nonuniform occurrence hat.

import Definitions.hex_70.hex_21.Def_DynApproxIdx_Main_TokenPeriodicFactors

namespace DynApproxIdx.Main

open PMEdits.Main

/-- The synchronized raw marks for these very same exact blocks, including
the maximal number of unmarked tokens in each occurrence hat. -/
def OrderedDominatingMarks (P X A : List ℕ) (p t : List ParseSymbol) (PS TS : Finset ℕ)
    (M : Finset (ℕ × ℕ)) (beta : ℕ) : Prop :=
  M.Nonempty ∧ PS=M.image (fun z => fragmentOwner p z.1) ∧ TS=M.image (fun z => fragmentOwner t (A.length+z.2)) ∧
  (∀ z∈M, AlignedMarkEnds P X A p t z) ∧ (∀ u∈M, ∀ z∈M, u.1 ≤ z.1 → u.2 ≤ z.2) ∧
  ((fragmentHat p 0 P.length) \ PS).card ≤ beta ∧ ((fragmentHat t A.length X.length) \ TS).card ≤ beta

/-- An odd factor from each periodic decomposition is an actual nonshared
token of the corresponding physical parse layer. Its raw coordinates are
exact, and the intervals intersect after expanding the text defect by 12kq. -/
def NearbyParseDefects (P X A : List ℕ) (p t : List ParseSymbol) (x : ParseSymbol) (k : ℕ) : Prop :=
  ∃ (Q : List ℕ) (a : ℕ) (Xs Ps : List (List ℕ)) (i j : ℕ)
    (ppre ppost tpre tpost : List ParseSymbol) (py ty : ParseSymbol),
    Primitive Q ∧ 0<a ∧ x.spell=qpow Q a ∧ IsQDecomp Q X Xs ∧ IsQDecomp Q P Ps ∧
    qpow Q (4*k) <:+ Xs.headD [] ∧ qpow Q (4*k) <+: Xs.getLastD [] ∧
    0 < i ∧ i+1<Xs.length ∧ Odd i ∧ 0<j ∧ j+1<Ps.length ∧ Odd j ∧
    p=ppre++py::ppost ∧ t=tpre++ty::tpost ∧ py≠x ∧ ty≠x ∧
    Ps[j]?=some py.spell ∧ Xs[i]?=some ty.spell ∧
    startPos Ps j=(fragmentSpelling ppre).length ∧ endPos Ps j=(fragmentSpelling ppre).length+py.spell.length ∧
    A.length+startPos Xs i=(fragmentSpelling tpre).length ∧
    A.length+endPos Xs i=(fragmentSpelling tpre).length+ty.spell.length ∧
    ∃ z : ℤ, (startPos Xs i:ℤ)-12*(k*Q.length:ℕ) ≤ z ∧ z<(endPos Xs i:ℤ)+12*(k*Q.length:ℕ) ∧
      (startPos Ps j:ℤ) ≤ z ∧ z<(endPos Ps j:ℤ)

end DynApproxIdx.Main


