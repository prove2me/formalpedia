-- Prove2me | Definitions.hex_e5.hex_17.Def_RS79M5
-- name    : RS79M5
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T00:47:31.733755+00:00
-- url     : https://prove2.me/theorems/e517bb19-5615-5147-9067-88f31b50c13f
-- title:
--   RSBounds mobius003 port RS79M5
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/RSBounds/BacklundCircleMajorantDef.lean

import Mathlib
-- ==== RSBounds.BacklundCircleMajorantDef ====

/-! The actual piecewise majorant used on Rosser's circle of radius 1.32. -/

namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

noncomputable def radius : ℝ := 33 / 25

/-- The two positive-part terms encode the critical and left strip slopes.
The correction `V` is needed only for `0 ≤ σ < 1`. -/
noncomputable def scalar (H L V σ : ℝ) : ℝ :=
  if 5 / 4 ≤ σ then Real.log ‖riemannZeta (σ : ℂ)‖
  else H + L / 2 * (max (1 - σ) 0 + max (-σ) 0) +
    if 0 ≤ σ ∧ σ < 1 then V else 0

noncomputable def heightLog (T : ℝ) : ℝ := Real.log (Real.log (T + radius))
noncomputable def powerLog (T : ℝ) : ℝ := Real.log ((T + radius) / (2 * Real.pi))
noncomputable def stripLog (T : ℝ) : ℝ :=
  Real.log ((T - radius) ^ 2 / ((T - radius) ^ 2 - 4))

noncomputable def majorant (T : ℝ) (z : ℂ) : ℝ :=
  scalar (heightLog T) (powerLog T) (stripLog T) z.re

end TernaryGoldbach.RSBounds.BacklundCircleMajorant


