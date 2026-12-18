-- Prove2me | Definitions.hex_c1.hex_33.Def_ExplainInfoDesign_TentUtility
-- name    : ExplainInfoDesign_TentUtility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:38.733942+00:00
-- url     : https://prove2.me/theorems/c13331d9-b164-5e3e-9d05-077a6f36121f
-- title:
--   The L-Lipschitz piecewise-linear utility of footnote 9
-- statement:
--   **Footnote 9** (p. 24). For a finite set $X\subseteq\mathbb Q$ and $L>0$, the $L$-Lipschitz piecewise-linear interim utility equal to $1$ at the points of $X$ and sloping downward with slope $L$ on either side of each of them: $u(x)=\max\big(0,\max_{q\in X}(1-L|x-q|)\big)$.
--
--   **Formalization Note.** The footnote counts $2|X|=4n+2$ pieces; the truncation at $0$ (needed for values in $[0,1]$ when $L$ is large) can add flat pieces between far-apart points. Every such $u$ equals $1$ exactly on $X$, which is all the reduction uses.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, footnote 9, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The `L`-Lipschitz piecewise-linear interim utility of footnote 9 (p. 24) for a finite set
`X ⊆ ℚ`: it equals `1` at the points of `X` and slopes downward with slope `L` on either side of
each of them, `u(x) = max(0, max_{q ∈ X} (1 - L |x - q|))`.

**Formalization Note.** The footnote counts `2|X|` linear pieces; the truncation at `0` (needed
for values in `[0, 1]` when `L` is large) can add flat pieces between far-apart points. -/
noncomputable def tentUtil (L : ℝ) (X : List ℚ) (x : ℝ) : ℝ :=
  (X.map (fun q : ℚ => 1 - L * |x - (q : ℝ)|)).foldr max 0

end ExplainInfoDesign


