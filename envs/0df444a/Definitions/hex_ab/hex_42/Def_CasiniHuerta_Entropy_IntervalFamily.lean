-- Prove2me | Definitions.hex_ab.hex_42.Def_CasiniHuerta_Entropy_IntervalFamily
-- name    : CasiniHuerta_Entropy_IntervalFamily
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:11.749188+00:00
-- url     : https://prove2.me/theorems/ab424a53-ada1-4f53-88c5-0f84e14a5da9
-- title:
--   Multi-interval entropy formulas (2) and (4) on finite unions of intervals
-- statement:
--   A finite union $X = X_1\cup\dots\cup X_p$ of open intervals $X_i = (a_i, b_i)$ of the real line is encoded by the finite set of endpoint pairs $(a_i, b_i)$, with $a_i < b_i$ and distinct intervals disjoint. Two such families are *disjoint* when each interval of one lies to the left or to the right of each interval of the other; the union of the two regions is then encoded by the union of the endpoint sets. A family is *separated* when distinct intervals also have disjoint closures.
--
--   1. **Hubeny–Rangamani entropy** (4), for a single-interval entropy function $S_1$:
--   $$S(X) = \sum_{i,j} S_1(|a_i - b_j|) - \sum_{i<j} S_1(|a_i - a_j|) - \sum_{i<j} S_1(|b_i - b_j|).$$
--   2. **Free massless Dirac entropy** (2), with ultraviolet cutoff $\epsilon$:
--   $$S(X) = \frac13\Big(\sum_{i,j}\log|a_i - b_j| - \sum_{i<j}\log|a_i - a_j| - \sum_{i<j}\log|b_i - b_j| - p\log\epsilon\Big).$$
--   3. For an entropy function $S$ on families, the mutual information is $I(X,Y) = S(X) + S(Y) - S(X\cup Y)$, as in (1).
--
--   **Formalization Note** The pairs $i<j$ are enumerated by ordering the intervals by their left endpoints; every summand is symmetric in $i, j$, so the value does not depend on how the intervals are indexed.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 1 (PDF 1), Eqs. (2), (3); p. 2 (PDF 2), Eq. (4)

import Mathlib

namespace CasiniHuerta.Entropy

/-- A finite union `X₁ ∪ ⋯ ∪ X_p` of open intervals `X_i = (a_i, b_i)` on the line, encoded by the
finite set of its endpoint pairs `(a_i, b_i)`, arXiv:0812.1773v2, Eqs. (2) and (4), pp. 1–2
(PDF 1–2): every pair has `a_i < b_i`, and distinct intervals are disjoint
(`b_i ≤ a_j` or `b_j ≤ a_i`). The represented subset of `ℝ` is `⋃ i, Set.Ioo a_i b_i`. -/
def IsIntervalFamily (X : Finset (ℝ × ℝ)) : Prop :=
  (∀ x ∈ X, x.1 < x.2) ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.2 ≤ y.1 ∨ y.2 ≤ x.1

/-- Two interval families whose intervals are pairwise disjoint (non-intersecting regions):
every interval of `X` lies to the left or to the right of every interval of `Y`. The union of the
two regions is then represented by the union `X ∪ Y` of the endpoint sets. -/
def DisjointFamilies (X Y : Finset (ℝ × ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x.2 ≤ y.1 ∨ y.2 ≤ x.1

/-- A finite family of open intervals with pairwise disjoint **closures** (no two intervals share
an endpoint): `b_i < a_j` or `b_j < a_i` for distinct intervals. Used where a cutoff
complement `-X_ε` must exist for small `ε` (arXiv:0812.1773v2, Eq. (29), p. 6). -/
def IsSeparatedIntervalFamily (X : Finset (ℝ × ℝ)) : Prop :=
  (∀ x ∈ X, x.1 < x.2) ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.2 < y.1 ∨ y.2 < x.1

/-- The Hubeny–Rangamani multi-interval entropy, arXiv:0812.1773v2, Eq. (4), p. 2 (PDF 2):
for `X = ⋃ (a_i, b_i)` and a single-interval entropy function `S₁`,
`S(X) = ∑_{i,j} S₁(|a_i - b_j|) - ∑_{i<j} S₁(|a_i - a_j|) - ∑_{i<j} S₁(|b_i - b_j|)`.

Formalization Note: the unordered pairs `i < j` are enumerated by ordering the intervals by their
left endpoints (`x.1 < y.1`); the summands are symmetric in `i, j`, so any indexing gives the same
value. -/
noncomputable def hrEntropy (S₁ : ℝ → ℝ) (X : Finset (ℝ × ℝ)) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ X, S₁ |x.1 - y.2|)
    - (∑ x ∈ X, ∑ y ∈ X with x.1 < y.1, S₁ |x.1 - y.1|)
    - (∑ x ∈ X, ∑ y ∈ X with x.1 < y.1, S₁ |x.2 - y.2|)

/-- The entropy of `p` intervals for a free massless Dirac field in two dimensions,
arXiv:0812.1773v2, Eq. (2), p. 1 (PDF 1), with ultraviolet cutoff `ε`:
`S(X) = (1/3) (∑_{i,j} log|a_i - b_j| - ∑_{i<j} log|a_i - a_j| - ∑_{i<j} log|b_i - b_j| - p log ε)`,
`p` the number of intervals.

Formalization Note: as in `hrEntropy`, `i < j` is realized by ordering left endpoints. Lean's
`Real.log 0 = 0`; for intervals with disjoint closures every logarithm has a positive argument. -/
noncomputable def diracEntropy (ε : ℝ) (X : Finset (ℝ × ℝ)) : ℝ :=
  (1 / 3) * ((∑ x ∈ X, ∑ y ∈ X, Real.log |x.1 - y.2|)
    - (∑ x ∈ X, ∑ y ∈ X with x.1 < y.1, Real.log |x.1 - y.1|)
    - (∑ x ∈ X, ∑ y ∈ X with x.1 < y.1, Real.log |x.2 - y.2|)
    - (X.card : ℝ) * Real.log ε)

/-- Mutual information (Eq. (1)) of an entropy function on interval families:
`I(X, Y) = S(X) + S(Y) - S(X ∪ Y)`. -/
noncomputable def familyMI (S : Finset (ℝ × ℝ) → ℝ) (X Y : Finset (ℝ × ℝ)) : ℝ :=
  S X + S Y - S (X ∪ Y)

end CasiniHuerta.Entropy


