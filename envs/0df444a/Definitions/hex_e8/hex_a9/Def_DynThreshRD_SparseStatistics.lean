-- Prove2me | Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
-- name    : DynThreshRD_SparseStatistics
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:57.280628+00:00
-- url     : https://prove2.me/theorems/e8a9e71f-c8c4-525f-bfbe-0ed53497535a
-- title:
--   Localized group moments at a sparse visit
-- statement:
--   At an active visit time $t$, the high-outcome group has label $2t$, and the bump-density group has label $2t+1$. The group moments are integrals in the standardized running variable of the triangular kernel against the intercept or one of the three regression coordinates. The empirical counterparts are group-restricted averages of the bandwidth-normalized weights times those regressors, divided by the square of the bandwidth to account for the group probability.
-- source:
--   Sparse one-visit example for Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, (C.1) and the centered response calculation (C.32).

import Definitions.hex_e4.hex_98.Def_DynThreshRD_SparseBounds
open MeasureTheory Finset
noncomputable section
namespace DynThreshRD.SparseDesign

/-- The two labels competing for the fixed effect at an active visit. -/
def groupLabel (t : ℕ) (isB : Bool) := 2*t + isB.toNat

/-- Relative density on the bandwidth scale. -/
def profile (isB : Bool) (u : ℝ) := if isB then bump u else 1

/-- Local regressors as a function of the standardized running variable. -/
def reg (u : ℝ) : Fin 3 → ℝ := let a : ℝ := if 0 ≤ u then 1 else 0; ![a,u,a*u]

/-- A missing coordinate denotes the intercept, so its moment is the total weight. -/
def mult (i : Option (Fin 3)) (u : ℝ) : ℝ := i.elim 1 (reg u)

/-- Population moment on the rescaled visit window. The leading coefficient is
the group probability divided by the square of the bandwidth. -/
def groupMoment (isB : Bool) (i : Option (Fin 3)) : ℝ :=
  (if isB then 1/4 else 1/2) * ∫ u, profile isB u * triangle u * mult i u

/-- Contribution of a single trajectory to the normalized localized moment. -/
def unitMoment (t : ℕ) (isB : Bool) (i : Option (Fin 3)) (ω : ℕ → Obs) : ℝ :=
  if ⌊Yt ω 0⌋₊ = groupLabel t isB then
    Kh triangle (width t) 0 (Zt ω t) * i.elim 1 (Xreg (width t) 0 ω t) / width t ^ 2
  else 0

/-- The empirical normalized moment in one active period. -/
def empiricalMoment {n : ℕ} (D : Sample n) (t : ℕ) (isB : Bool) (i : Option (Fin 3)) : ℝ :=
  (1/(n:ℝ))*∑ l, unitMoment t isB i (D l)

end DynThreshRD.SparseDesign


