-- Prove2me | Definitions.hex_92.hex_67.Def_CJLT2026_Defs
-- name    : CJLT2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T19:20:57.99952+00:00
-- url     : https://prove2.me/theorems/92672c80-a332-57ce-9a20-2327146e54ea
-- title:
--   The potential Phi, its derivative formula, the loss function and the constant 1 - 1/e^2
-- statement:
--   Phi(y) = e^{-2} for y < e^{-2} and y ln(1/y) / (4 - ln(1/y)) otherwise; PhiDeriv(y) = 0 for y < e^{-2} and -(2 - ln(1/y))^2 / (4 - ln(1/y))^2 otherwise; lossFn B phi bl bh v = the integral from bl to bh of B(b) max(v - phi(b), 0) / (max(v, phi(b)) - b); poaBound = 1 - e^{-2}.
-- source:
--   Z. Chen, Y. Jin, P. Lu and Z. G. Tang, The Price of Anarchy for First-Price Auctions: A Short Proof of the 1 - 1/e^2 Lower Bound, arXiv:2612.20236 (2026), Lemma 1 and the proof of Lemma 2

import Mathlib

/-!
# Definitions for Chen, Jin, Lu and Tang (2026),
# "The Price of Anarchy for First-Price Auctions: A Short Proof of the 1 - 1/e^2 Lower Bound"
# (arXiv:2612.20236)

The note's new contribution is Section 3: Lemma 1 (welfare loss is at most `E[loss(max v)]`) and
Lemma 2 (`loss(v) ≤ e^{-2} v`), proved with the potential function `Φ`. This file defines the
objects of Lemma 2 and of the final combination step.

* `Phi y`: the potential `Φ(y) = e^{-2}` for `y < e^{-2}` and `y ln(1/y) / (4 - ln(1/y))`
  otherwise (the paper uses it on `[0,1]`).
* `PhiDeriv y`: the footnote's formula for `Φ'(y)`: `0` for `y < e^{-2}` and
  `-(2 - ln(1/y))^2 / (4 - ln(1/y))^2` otherwise.
* `lossFn B φ bl bh v`: the paper's `loss(v) = ∫_{bl}^{bh} B(b) (v - φ(b))_+ / (max(v, φ(b)) - b) db`,
  for the first-order bid CDF `B`, the bid-to-value mapping `φ` and the support endpoints
  `bl < bh` of `B`.
* `poaBound = 1 - e^{-2}`, the Price of Anarchy of first-price auctions.
-/

open Real

namespace CJLT2026

/-- The potential function `Φ` of the proof of Lemma 2. -/
noncomputable def Phi (y : ℝ) : ℝ :=
  if y < exp (-2) then exp (-2) else y * log (1 / y) / (4 - log (1 / y))

/-- The derivative of `Φ` as given in the paper's footnote (and `0` on `[0, e^{-2})`). -/
noncomputable def PhiDeriv (y : ℝ) : ℝ :=
  if y < exp (-2) then 0 else -((2 - log (1 / y)) ^ 2 / (4 - log (1 / y)) ^ 2)

/-- The paper's welfare-loss function `loss(v)` (Lemma 1). -/
noncomputable def lossFn (B φ : ℝ → ℝ) (bl bh v : ℝ) : ℝ :=
  ∫ b in bl..bh, B b * max (v - φ b) 0 / (max v (φ b) - b)

/-- The Price of Anarchy of first-price auctions, `1 - 1/e^2`. -/
noncomputable def poaBound : ℝ := 1 - exp (-2)

end CJLT2026


