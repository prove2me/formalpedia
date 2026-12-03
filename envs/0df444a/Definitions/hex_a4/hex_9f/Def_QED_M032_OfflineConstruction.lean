-- Prove2me | Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
-- name    : QED_M032_OfflineConstruction
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-02T22:21:45.26347+00:00
-- url     : https://prove2.me/theorems/a49fe329-f124-5494-afcb-b76142ae6794
-- title:
--   QED-M032: operation profile of the offline pruned five-term recursion
-- statement:
--   **The operation profile of the pruned five-term recursion in Tomar's offline thin-product theorem.**
--
--   The offline thin-product theorem of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, Theorem 5.1, pads the inner dimension $D$ to a power of four, $4^{m-1} < D \le 4^m$ (with $m=1$ for $D=1$), sets $L = \lceil cm\rceil$, $K = \binom{L}{m}$, $N_0 = 4^{L-m}$, and uses $K_g \ge K/144$ good sets of $m$ levels (the paper's $\mu_\infty^2 = 1/144$, from Majdoddin, Lemma 4.1).  With $H(x)=-x\ln x-(1-x)\ln(1-x)$ and
--   $$
--   f(y)=H(y)+y\ln 4-\tfrac12\ln 2,\qquad
--   b_c(y)=c\left(H\!\left(\frac{1-y}{c}\right)-H\!\left(\frac1c\right)\right)+y\ln 4,
--   $$
--   put $g = -\max\{f(y),b_c(y)\}$.
--
--   The proof bounds the work of the algorithm by three quantities.
--
--   * `leafOps`: the pruned recursions visit $O((2m+1)(m+1)(L+1)^2 N^2 e^{-2mg})$ leaves and spend $O(L^2)$ operations per visited leaf, so their cost is at most a constant times
--   $$
--   L^2\,(2m+1)(m+1)(L+1)^2\,N^2\,e^{-2mg}.
--   $$
--   * `encodingOps`: the band encodings cost at most a constant times
--   $$
--   \frac{m\,25^L\,N}{K_g\,N_0}.
--   $$
--   * `setupOps`: the re-indexing maps, the lists of good sets, the tiling and the location of the output strings cost at most a constant times
--   $$
--   N L^4 + \frac{L N^2}{N_0^2} + L^2 |W|,
--   $$
--   where $|W|$ is the number of requested entries.
--
--   `offlineCost` is the sum of the three.  The three child theorems `thin_prod_offline_algorithm`, `thin_prod_offline_leaf_analysis` and `thin_prod_offline_encoding_analysis` split the construction of `thin_prod_offline_construction` into the algorithm (correctness and the bound `O(offlineCost)`) and the two analyses (leaves, encodings and tiles).
--
--   **Formalization Note.** The definitions live in the namespace `OpenProblems.QEDM032` and use the word-RAM model and the entropy exponents `f`, `b`, `A` from `Definitions.Def_QED_M032` and `Definitions.Def_QED_M032_Offline`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16, paragraphs 'The construction', 'The algorithm', 'Leaves' and 'Encodings and tiles'; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline

/-!
# QED-M032: the operation profile of Tomar's offline thin-product algorithm

This file records the parameters and the operation bounds of the pruned five-term
recursion used in the proof of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds
Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026,
hexagon:2611.00388v1), Section 5, pp. 14--16.

The algorithm pads the inner dimension `D` to a power of four, `4^(m-1) < D ≤ 4^m`
(with `m = 1` for `D = 1`), sets `L = ⌈c m⌉`, `K = C(L, m)`, `N₀ = 4^(L-m)`, and uses
`K_g ≥ K/144` good sets of `m` levels (the paper's `µ∞² = 1/144`).  The three operation
bounds are

* `leafOps`: the cost of the pruned recursions, `O(L² (2m+1)(m+1)(L+1)² N² e^{-2mg})`,
  where `g = -max {f y, b c y}` and `e^{2m}` is the padded inner dimension;
* `encodingOps`: the cost of the band encodings, `O(m 25^L N / (K_g N₀))`;
* `setupOps`: the re-indexing maps, the lists of good sets, the tiling and the output
  locations, `O(N L⁴ + L N²/N₀² + L² |W|)`.

`offlineCost` is their sum.  The theorems
`thin_prod_offline_algorithm`, `thin_prod_offline_leaf_analysis` and
`thin_prod_offline_encoding_analysis` decompose the construction of
`thin_prod_offline_construction` into the algorithm and these two analyses.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- `m(D)`, the number of levels after padding the inner dimension to a power of four:
`4^(m-1) < D ≤ 4^m` for `D ≥ 2`, and `m = 1` for `D = 1`. -/
def padLevel (D : ℕ) : ℕ := if D ≤ 1 then 1 else Nat.log 4 (D - 1) + 1

/-- The padded inner dimension `4^m`. -/
def padDim (D : ℕ) : ℕ := 4 ^ padLevel D

/-- `L = ⌈c m⌉`, the number of levels of a squared run. -/
def levelCount (c : ℝ) (D : ℕ) : ℕ := ⌈c * (padLevel D : ℝ)⌉₊

/-- `K = C(L, m)`, the number of blocks in a band. -/
def blockCount (c : ℝ) (D : ℕ) : ℕ := Nat.choose (levelCount c D) (padLevel D)

/-- `N₀ = 4^(L-m)`, the block size. -/
def blockSize (c : ℝ) (D : ℕ) : ℕ := 4 ^ (levelCount c D - padLevel D)

/-- `K_g`, the number of good sets of `m` levels; at least `K/144`, since the paper's
`µ∞²` is `1/144` (Majdoddin, Lemma 4.1). -/
def goodSetCount (c : ℝ) (D : ℕ) : ℕ := max 1 (blockCount c D / 144)

/-- The exponent `g = -max {f y, b c y}` of the saving in the number of leaves. -/
def gExp (c y : ℝ) : ℝ := -(max (f y) (b c y))

/-- The operation bound for the pruned recursions.  The paper bounds the number of
visited leaves by `O((2m+1)(m+1)(L+1)² N² e^{-2mg})` and spends `O(L²)` operations
per visited leaf. -/
def leafOps (c y : ℝ) (N D : ℕ) : ℝ :=
  (levelCount c D : ℝ) ^ 2 * ((2 * padLevel D + 1 : ℕ) : ℝ) *
      ((padLevel D + 1 : ℕ) : ℝ) * ((levelCount c D + 1 : ℕ) : ℝ) ^ 2 *
      (N : ℝ) ^ 2 * Real.exp (-(2 * (padLevel D : ℝ) * gExp c y))

/-- The operation bound for the band encodings: `m 25^L N / (K_g N₀)`. -/
def encodingOps (c : ℝ) (N D : ℕ) : ℝ :=
  (padLevel D : ℝ) * (25 : ℝ) ^ (levelCount c D) * (N : ℝ) /
    ((goodSetCount c D : ℝ) * (blockSize c D : ℝ))

/-- The operation bound for the setup: the re-indexing maps, the lists of good sets,
the tiling and the location of the output strings. -/
def setupOps (c : ℝ) (N D pairs : ℕ) : ℝ :=
  (N : ℝ) * (levelCount c D : ℝ) ^ 4 +
    (levelCount c D : ℝ) * (N : ℝ) ^ 2 / (blockSize c D : ℝ) ^ 2 +
    (levelCount c D : ℝ) ^ 2 * (pairs : ℝ)

/-- The total operation bound of the offline thin-product algorithm. -/
def offlineCost (c y : ℝ) (N D pairs : ℕ) : ℝ :=
  leafOps c y N D + encodingOps c N D + setupOps c N D pairs

end

end OpenProblems.QEDM032


