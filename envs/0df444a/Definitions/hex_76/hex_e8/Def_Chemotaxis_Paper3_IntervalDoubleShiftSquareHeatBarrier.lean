-- Prove2me | Definitions.hex_76.hex_e8.Def_Chemotaxis_Paper3_IntervalDoubleShiftSquareHeatBarrier
-- name    : Chemotaxis_Paper3_IntervalDoubleShiftSquareHeatBarrier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:45.136308+00:00
-- url     : https://prove2.me/theorems/76e83887-212c-50ee-8580-19ab35a541fa
-- title:
--   Time translation for a heat barrier with an independent anchor
-- statement:
--   For $s,\delta\in\mathbb R$ and $F$ defined on $\mathbb R^2$, define the translated field by
--   $$
--   \widetilde F(r,x)=F(s-\delta+r,x).
--   $$
--   In particular, $\widetilde F(\delta,x)=F(s,x)$.
--
--   The translation makes heat time $\delta$ correspond to physical time $s$ while leaving the physical restart time unchanged.
-- source:
--   Chemotaxis/Paper3/IntervalDoubleShiftSquareHeatBarrier.lean, lines 12-18, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Set
noncomputable section
namespace Chemotaxis.Paper3
/-- Pull a physical-time field back so that heat time `δ` corresponds to the
physical anchor time `s`.  Keeping the two shifts independent avoids the
repository convention `S_N(0)f = 0` without moving the solution's restart
time. -/
def squareHeatAnchorPullback
    (s δ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun r x => F (s - δ + r) x
end Chemotaxis.Paper3
end
end


