-- Prove2me | Definitions.hex_45.hex_29.Def_PersuadeLearn_DeltaStar
-- name    : PersuadeLearn_DeltaStar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:01.098383+00:00
-- url     : https://prove2.me/theorems/45298763-82fb-5bb6-a910-7ca0f197b5ed
-- title:
--   The class $\Delta^*(\Gamma)$ (§4.4)
-- statement:
--   Grid points $z_j$ with $j$ even (odd) are even (odd); finite endpoints count as both. $\Delta^*(\Gamma)$ is the set of positive finite measures supported on the even points or on the odd points.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 4.4, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid

open MeasureTheory

namespace PersuadeLearn

/-- The even grid points (arXiv:2407.13964v1, Section 4.4, p. 26 (PDF 26)): `z_j` with `j` even,
together with the finite endpoints `z_a`, `z_b`, which count as both even and odd. -/
def Grid.evenPts (Γ : Grid) : Set Belief :=
  {x | ∃ j ∈ Γ.idx, Γ.z j = x ∧ (Even j ∨ ¬ Γ.IsInterior j)}

/-- The odd grid points: `z_j` with `j` odd, together with the finite endpoints. -/
def Grid.oddPts (Γ : Grid) : Set Belief :=
  {x | ∃ j ∈ Γ.idx, Γ.z j = x ∧ (Odd j ∨ ¬ Γ.IsInterior j)}

/-- `Δ*(Γ)` (arXiv:2407.13964v1, Section 4.4, p. 26 (PDF 26)): the positive finite measures that
are supported on the even points or on the odd points of the grid. -/
def DeltaStar (Γ : Grid) (μ : Measure Belief) : Prop :=
  IsFiniteMeasure μ ∧ (μ Γ.evenPtsᶜ = 0 ∨ μ Γ.oddPtsᶜ = 0)

end PersuadeLearn


