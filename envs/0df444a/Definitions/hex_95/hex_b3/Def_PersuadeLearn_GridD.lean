-- Prove2me | Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD
-- name    : PersuadeLearn_GridD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:00.73253+00:00
-- url     : https://prove2.me/theorems/95b3b186-ae61-5533-a8d5-11a7164b72fa
-- title:
--   The constant $D(\Gamma)$ of equation (5)
-- statement:
--   $D(\Gamma)=\sup_{j\le0}\frac{l-z_{j-1}}{l-z_j}$ under the normalization $l\in(z_0,z_1]$; equivalently, the supremum over indices $j$ with $j-1\in Z$ and $z_j<l$. It is computed in $[1,\infty]$, with the empty supremum read as $D=1$.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 4, equation (5), p. 19 (PDF 19)

import Mathlib
import Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid

open MeasureTheory

namespace PersuadeLearn

/-- The constant `D(Γ) = sup_{j ≤ 0} (l − z_{j−1})/(l − z_j)` of equation (5)
(arXiv:2407.13964v1, Section 4, p. 19 (PDF 19)), where the indices are normalized so that
`l ∈ (z_0, z_1]` and the supremum runs over indices `j ≤ 0` with `j − 1 ∈ Z`.

**Formalization Note.** Stated without the renaming: under the normalization `l ∈ (z_0, z_1]`,
`j ≤ 0` is exactly `z_j < l`, so the supremum runs over indices `j` with `j − 1 ∈ Z` and
`z_j < l`. The value lives in `ℝ≥0∞`, so an unbounded supremum is `∞` rather than a junk real
value. The empty supremum (for instance `a = 0`) is read as `D = 1`, which the `max 1` gives;
every ratio exceeds `1`, so the `max` changes nothing otherwise. -/
noncomputable def gridD (Γ : Grid) (l : ℝ) : ENNReal :=
  max 1 (⨆ j ∈ {j : ℤ | j ∈ Γ.idx ∧ j - 1 ∈ Γ.idx ∧ (Γ.z j : ℝ) < l},
    ENNReal.ofReal ((l - Γ.z (j - 1)) / (l - Γ.z j)))

end PersuadeLearn


