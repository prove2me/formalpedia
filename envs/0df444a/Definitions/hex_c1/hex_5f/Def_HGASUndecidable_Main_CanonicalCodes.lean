-- Prove2me | Definitions.hex_c1.hex_5f.Def_HGASUndecidable_Main_CanonicalCodes
-- name    : HGASUndecidable_Main_CanonicalCodes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T06:17:58.825085+00:00
-- url     : https://prove2.me/theorems/c15ffb9d-3c38-5f17-915d-a02f46cba11f
-- title:
--   Canonical (sorted) codes of rational polynomial fields, the padding code and the input code of Theorem 10.1
-- statement:
--   Canonical codes for rational polynomials and polynomial vector fields.
--
--   For a polynomial $p\in\mathbb Q[x_0,\dots,x_{n-1}]$, the **canonical term list** lists one pair (exponent list, coefficient) for each monomial of the support of $p$, in increasing lexicographic order of the exponent lists $(\alpha_0,\dots,\alpha_{n-1})$. The **canonical code** of a field $(p_0,\dots,p_{n-1})$ with declared degree $d$ is the code of $(n,d,\text{terms})$, where the terms are the triples (coordinate, exponent list, coefficient), with the coordinates in increasing order and each coordinate's terms in the canonical order.
--
--   On top of this the module defines: the canonical code `paddingCodeC` of the padded field of Lemma 6.1; the guarded code map `guardedPaddingMapC`, which returns an invalid fallback code on malformed input; and the canonical code `sphereInputCodeC` of the input $(X,a,D)$ of Theorem 10.1 for a fixed list of dimensions.
--
--   **Formalization Note** The earlier `polynomialTerms`, `encodePolys`, `paddingCode` and `sphereInputCode` list the support through `Finset.toList`, whose order is fixed only by a choice function. The natural number they return is therefore not determined by the polynomial, and a statement that such a map is computable cannot be proved or refuted (observation of CGTMoyano). Here the list is the sorted list of a finite set, so the code is determined by the polynomial alone. The sum of the monomials of the canonical term list equals the polynomial, and the list has no repeated exponent list (both checked in Lean).
-- source:
--   Shevchenko, Liu, Liu (2026), arXiv:2610.12434 (SHA-256 72e185f4750fe9bb72a2f146b2802fa13a97dcdd4f66e0e762b703dc7ddd77a8), Lemma 6.1, printed p. 35 (PDF 37), and step (ii) of the proof of Theorem 2.1

import Definitions.hex_7d.hex_fc.Def_HGASUndecidable_Main_PaddingCodes

open Filter Topology MeasureTheory
open scoped BigOperators

namespace HGASUndecidable.Main

noncomputable section

/-- The exponent vectors of the monomials of `p`, written as lists of length `n`, in increasing
lexicographic order. The list is determined by `p` alone: it is the sorted list of a finite set. -/
def supportExponents {n : ℕ} (p : QPoly n) : List (List ℕ) :=
  (p.support.image (fun m => List.ofFn (fun i : Fin n => m i))).sort (· ≤ ·)

/-- The canonical term list of `p`: one pair (exponent list, coefficient) for each monomial of the
support, in increasing lexicographic order of the exponent lists. Unlike `polynomialTerms`, the
order does not depend on a choice of enumeration of the support. -/
def polynomialTermsC {n : ℕ} (p : QPoly n) : List (List ℕ × ℚ) :=
  (supportExponents p).map (fun l =>
    (l, p.coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin n => l[j.val]?.getD 0))))

/-- The canonical code of a polynomial field with declared degree `d`: coordinates in increasing
order, and inside each coordinate the canonical term list. -/
def encodePolysC {n : ℕ} (d : ℕ) (p : Fin n → QPoly n) : ℕ :=
  Encodable.encode ((n, d, (List.ofFn (fun i : Fin n =>
    (polynomialTermsC (p i)).map (fun t => (i.val, t)))).flatten) : RawFieldCode)

/-- The canonical code of the padded field of Lemma 6.1. -/
def paddingCodeC {m n : ℕ} (h : m ≤ n) (j : ℕ)
    (terms : List (ℕ × List ℕ × ℚ)) : ℕ :=
  encodePolysC (3+2*j) (paddingPolys h j (codePolys (m,3,terms)))

/-- The guarded code map of `guardedPaddingMap`, with the canonical padding code. -/
def guardedPaddingMapC (n₀ k₀ n j : ℕ) [DecidablePred ValidCode]
    (hn : Nat.choose (n₀+k₀-1) k₀ ≤ n) (f : ℕ → ℕ) (e : ℕ) : ℕ :=
  (((decodeField e).bind fun c =>
    if ValidCode c ∧ c.1 = n₀ ∧ c.2.1 = 2*k₀+1 then
      (decodeField (f (Encodable.encode c))).bind fun q =>
        if ValidCode q ∧ q.1 = Nat.choose (n₀+k₀-1) k₀ ∧ q.2.1 = 3 then
          some (paddingCodeC hn j q.2.2)
        else none
    else none).getD
    (Encodable.encode ((0, 1, []) : RawFieldCode)))

/-- The canonical code of the input `(X, a, D)` of Theorem 10.1 for a fixed list of dimensions. -/
def sphereInputCodeC {k : ℕ} (dims : Fin k → ℕ) (D : ℕ)
    (X : Fin (∑ i, dims i) → QPoly (∑ i, dims i)) (a : QPoly (∑ i, dims i)) : ℕ :=
  Encodable.encode (List.ofFn dims, D, encodePolysC 0 X, polynomialTermsC a)

end
end HGASUndecidable.Main


