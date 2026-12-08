-- Prove2me | Definitions.hex_04.hex_24.Def_PhotonicLXEB_swapCoeff
-- name    : PhotonicLXEB_swapCoeff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:08.198756+00:00
-- url     : https://prove2.me/theorems/042427c4-4c26-5444-a755-840fee029b5a
-- title:
--   Bosonic swap coefficients $c_{k,q}$ (Eq. (23))
-- statement:
--   For $0\le k,q\le n$,
--   $$c_{k,q}=\frac{2n-2k+1}{2n-k+1}\binom nk\binom nq\sum_{l=\max(0,k-q)}^{\min(k,n-q)}(-1)^{k-l}\frac{\binom kl\binom{n-k}{l+q-k}}{\binom{2n-k}{n-l}}\in\mathbb Q.$$
--
--   **Formalization Note** In ℕ, `k - q` is $\max(0,k-q)$; on the summation range every natural subtraction is exact. The leading factor is computed in ℚ.
-- source:
--   arXiv:2604.15258v2, Lemma 1, Eq. (23), p. 10

import Mathlib

namespace PhotonicLXEB

/-!
# The bosonic swap coefficients `c_{k,q}` (Eq. (23))

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Lemma 1, Eq. (23), p. 10
(= (A24), p. 28):

`c_{k,q} = (2n − 2k + 1)/(2n − k + 1) · C(n, k) C(n, q) ·`
`Σ_{l = max(0, k − q)}^{min(k, n − q)} (−1)^{k−l} C(k, l) C(n − k, l + q − k) / C(2n − k, n − l)`,

for `0 ≤ k, q ≤ n`, a rational number. In `ℕ`, `k - q` is `max(0, k − q)`; on the summation range
`l ≤ k`, `l + q ≥ k` and `l ≤ n`, so every subtraction below is exact; the leading factor is
computed in `ℚ`.
-/

/-- `c_{k,q}` of Eq. (23) (for `0 ≤ k, q ≤ n`). -/
def swapCoeff (n k q : ℕ) : ℚ :=
  (2 * (n : ℚ) - 2 * k + 1) / (2 * (n : ℚ) - k + 1) * (n.choose k : ℚ) * (n.choose q : ℚ) *
    ∑ l ∈ Finset.Icc (k - q) (min k (n - q)),
      (-1 : ℚ) ^ (k - l) * ((k.choose l : ℚ) * ((n - k).choose (l + q - k) : ℚ)) /
        ((2 * n - k).choose (n - l) : ℚ)

end PhotonicLXEB


