-- Prove2me | Definitions.hex_b9.hex_6c.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineRectangle
-- name    : Chemotaxis_Paper1_WholeLineChiPosHalfLineRectangle
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:43.58052+00:00
-- url     : https://prove2.me/theorems/b96cdd3a-9987-578a-82b1-1a1629951d2a
-- title:
--   Eventual rectangles on a moving left half-line
-- statement:
--   A rectangle consists of a floor $\ell$, a ceiling $M$, a starting time $T$, and a left half-line endpoint $b$. It requires $0<\ell<1<M$ and strictly positive floor and ceiling equilibrium residuals evaluated at $(M,\ell)$ and $(\ell,M)$, respectively. If $u_c$ is the solution in the frame of speed $c$, the bounds are
--   $$
--   \forall t\ge T\quad\forall z\le b\qquad \ell\le u_c(t,z)\le M.
--   $$
--   A step with tolerance $\delta$ records $\ell_{\mathrm{old}}\le\ell_{\mathrm{new}}$, $M_{\mathrm{new}}\le M_{\mathrm{old}}$, and $b_{\mathrm{new}}\le b_{\mathrm{old}}$, together with a floor budget on $1-\ell_{\mathrm{new}}^\alpha$.
--
--   The rectangle records eventual two-sided control on a left half-line. The step permits tighter bounds on a smaller half-line as the spatial buffer grows.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineRectangle.lean, lines 33-61, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_6b.hex_d9.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleTargets
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventual rectangle for the co-moving solution on a left half-line. -/
structure ChiPosHalfLineRectangle
    (p : CMParams) (c : ℝ) (u : ℝ → ℝ → ℝ) where
  ell : ℝ
  M : ℝ
  start : ℝ
  cut : ℝ
  ell_pos : 0 < ell
  ell_lt_one : ell < 1
  one_lt_M : 1 < M
  floor_margin : 0 < chiPosFloorGap p M ell
  ceiling_margin : 0 < chiPosCeilingGap p ell M
  bounds : ∀ t, start ≤ t → ∀ z, z ≤ cut →
    ell ≤ coMovingPath c u t z ∧ coMovingPath c u t z ≤ M
/-- The numerical data carried from one half-line round to the next.  The
`cut` is allowed to move left, which is what a growing buffer requires. -/
structure ChiPosHalfLineRectangleStep
    (p : CMParams) {c : ℝ} {u : ℝ → ℝ → ℝ} (δ : ℝ)
    (old new : ChiPosHalfLineRectangle p c u) : Prop where
  ell_le : old.ell ≤ new.ell
  M_le : new.M ≤ old.M
  cut_le : new.cut ≤ old.cut
  floor_budget :
    1 - new.ell ^ p.α ≤
      p.χ * (new.ell ^ (p.m - 1) * (old.M ^ p.γ - new.ell ^ p.γ)) + δ
  ceiling_budget :
    new.M ^ p.α - 1 ≤
      p.χ * (new.M ^ (p.m - 1) * (new.M ^ p.γ - new.ell ^ p.γ)) + δ
end Chemotaxis.Paper1
end
end


