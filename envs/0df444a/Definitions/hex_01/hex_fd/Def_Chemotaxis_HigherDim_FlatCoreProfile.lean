-- Prove2me | Definitions.hex_01.hex_fd.Def_Chemotaxis_HigherDim_FlatCoreProfile
-- name    : Chemotaxis_HigherDim_FlatCoreProfile
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:21.102884+00:00
-- url     : https://prove2.me/theorems/01fd2bc2-fadf-5469-aed4-71bd33ccb822
-- title:
--   Flat-core cubic profile
-- statement:
--   For $\rho\in\mathbb R$ and $x_0,x\in\mathbb R^n$, the profile is
--
--   $$\bigl(\max\{0,\|x-x_0\|^2-\rho^2\}\bigr)^3.$$
--
--   It supplies a spatial profile that vanishes wherever $\|x-x_0\|^2\le\rho^2$, in particular on the closed ball of radius $\rho$ when $\rho\ge0$, and grows cubically in the positive excess of squared distance over $\rho^2$.
-- source:
--   Chemotaxis/HigherDim/FlatCoreProfile.lean, lines 212-215, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim.FlatCore
/-- The flat-core cubic profile, zero on the closed ball of radius ρ. -/
noncomputable def coreProfile {n : ℕ} (ρ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2)) ^ 3
end Chemotaxis.HigherDim.FlatCore
end


