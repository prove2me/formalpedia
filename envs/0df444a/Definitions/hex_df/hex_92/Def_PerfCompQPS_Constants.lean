-- Prove2me | Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants
-- name    : PerfCompQPS_Constants
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:00.964451+00:00
-- url     : https://prove2.me/theorems/df921ed7-89d2-567f-965d-769e5689226a
-- title:
--   The soundness functions g_EPR(s) = 1/2 + √(s(1−s)), g_inward(s) = (1+√s)/2 and s⋆ = ½(1 + (1+√2)/√6)
-- statement:
--   $g_{\mathrm{EPR}}(s):=\tfrac12+\sqrt{s(1-s)}$, $g_{\mathrm{inward}}(s):=\tfrac{1+\sqrt s}{2}$ and $s_\star:=\tfrac12\big(1+\tfrac{1+\sqrt2}{\sqrt6}\big)$.
--
--   **Formalization Note** `Real.sqrt` is $0$ on negative arguments; every use below has $s\in[0,1]$ or a hypothesis that makes the statement hold for other $s$.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Section 1.1, p. 3 (s⋆); Lemma 2.6, p. 11 (g_EPR); Theorem 3.1, p. 13 (g_inward)

import Mathlib

/-!
# The soundness functions `g_EPR`, `g_inward` and the threshold `s⋆`

Liu and Vidick, arXiv:2609.15926v3, p. 3 (`s⋆`), p. 4 and Lemma 2.6, p. 11 (`g_EPR`), Theorem 3.1,
p. 13 (`g_inward`).
-/

namespace PerfCompQPS

/-- `g_EPR(s) := 1/2 + √(s(1 − s))` (Lemma 2.6, p. 11). -/
noncomputable def gEPR (s : ℝ) : ℝ := 1 / 2 + Real.sqrt (s * (1 - s))

/-- `g_inward(s) := (1 + √s)/2` (Theorem 3.1, p. 13). -/
noncomputable def gInward (s : ℝ) : ℝ := (1 + Real.sqrt s) / 2

/-- `s⋆ := ½ (1 + (1 + √2)/√6)` (p. 3). -/
noncomputable def sStar : ℝ := (1 + (1 + Real.sqrt 2) / Real.sqrt 6) / 2

end PerfCompQPS


