-- Prove2me | Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
-- name    : SymBoolFunc_BinomialTilt
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:19:00.238035+00:00
-- url     : https://prove2.me/theorems/8bf0630b-4442-572f-950d-afd9c17eb011
-- title:
--   The small-arc angular radius $\varepsilon_0=e^{-3/2}\sqrt{r/n}$
-- statement:
--   - **`smallArcRadius n r`** $=\varepsilon_0=c_0\sqrt{r/n}$ with $c_0=e^{-3/2}$.
--
--   In Section 4.3, $\varepsilon_0$ is the angular radius of the arc about $-1$ on which the twisted, biased binomial sums of the sign word are at most $e^{-r}$ (eq. (4.4)). It also sets the half-width $\tau_0=\tanh(\varepsilon_0/2)$ of the probability interval $[p_-,p_+]$. In Section 4.6 it is the arc width $\varepsilon$ fed into Lemma 4.3 to make the integer Hankel determinants vanish.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.3 (definition of $c_0$, $\varepsilon_0$ after Lemma 4.2) and Section 4.6. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/BinomialTilt.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments

namespace SymBoolFunc

open Finset

/-- The angular radius in the small-arc construction. -/
noncomputable def smallArcRadius (n r : ℕ) : ℝ :=
  Real.exp (-(3 / 2 : ℝ)) * Real.sqrt ((r : ℝ) / n)

end SymBoolFunc


