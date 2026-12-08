-- Prove2me | Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
-- name    : ApproxDegradable_binEnt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:27.622277+00:00
-- url     : https://prove2.me/theorems/3764c68d-ad40-59ae-ad8b-5f3bb3f4dc5e
-- title:
--   Binary entropy $h$ in bits
-- statement:
--   The binary entropy function in bits (p. 2):
--   $$h(\alpha)=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha),\qquad \alpha\in[0,1].$$
--
--   **Formalization Note** Written with `Real.logb 2`; since `Real.logb 2 0 = 0`, $h(0)=h(1)=0$ (the convention $0\log0=0$). The paper defines $h$ on $[0,1]$ only; the formula is also evaluated outside $[0,1]$ by Lean (a junk value), but every statement of this mission applies $h$ to $\varepsilon/2$ with $0\le\varepsilon\le2$, to $\min(\varepsilon/2,1-1/|E|)\in[0,1]$, or to $\varepsilon/(2+\varepsilon)\in[0,1)$ with $\varepsilon\ge0$.
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Section 2, Notation, p. 2

import Mathlib

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3,
Section 2, Notation, p. 2: "The logarithm with base 2 is denoted by log(·) … The binary entropy
function is defined as h(α) := −α log(α) − (1 − α) log(1 − α), for α ∈ [0, 1]."
-/

namespace ApproxDegradable

/-- The binary entropy in bits, `h(α) = −α log₂ α − (1 − α) log₂ (1 − α)` (p. 2). The paper
defines `h` on `[0, 1]` only; every statement of this mission applies `h` to an argument in
`[0, 1]` (`ε/2` with `0 ≤ ε ≤ 2`, or `ε/(2+ε)` with `ε ≥ 0`). `Real.logb 2 0 = 0` gives
`h(0) = h(1) = 0`, the usual `0 log 0 = 0`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

end ApproxDegradable


