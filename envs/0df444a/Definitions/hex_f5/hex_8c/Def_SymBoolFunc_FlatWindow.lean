-- Prove2me | Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
-- name    : SymBoolFunc_FlatWindow
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:22:59.876207+00:00
-- url     : https://prove2.me/theorems/f58c0d78-572b-5785-aa72-e4228756bafd
-- title:
--   Tilt half-width $\tau_0=\tanh(\varepsilon_0/2)$ and decay constant $\kappa_0=c_0^2/256$
-- statement:
--   - **`tiltWidth n r`** $=\tau_0=\tanh(\varepsilon_0/2)$, with $\varepsilon_0=e^{-3/2}\sqrt{r/n}$. It is the half-width of the probability interval $[p_-,p_+]=[(1-\tau_0)/2,(1+\tau_0)/2]$.
--   - **`flatteningDecay`** $=\kappa_0=c_0^2/256=e^{-3}/256$, the absolute constant in the flattening error $1-b_k\le2e^{-\kappa_0r}$ on $J_0$ (eq. (4.6)).
--
--   In Section 4.3, $\tau_0$ defines the central block $J_0=\{k:|k-n/2|\le n\tau_0/4\}$ and the averaging interval for the weights $b_k$. The constant $\kappa_0$ gives the depth $3(n+1)e^{-\kappa_0r}$ of the spectral hole of $\mathcal A$ in (4.8).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.3 (definitions of $\tau_0$, $p_\pm$ and $\kappa_0$, eq. (4.6)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FlatWindow.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights

namespace SymBoolFunc

open Set

/-- Half-width of the tilted probability interval. -/
noncomputable def tiltWidth (n r : ℕ) : ℝ := Real.tanh (smallArcRadius n r / 2)

/-- The absolute decay constant used throughout the central-recurrence construction. -/
noncomputable def flatteningDecay : ℝ := Real.exp (-(3 / 2 : ℝ)) ^ 2 / 256

end SymBoolFunc


