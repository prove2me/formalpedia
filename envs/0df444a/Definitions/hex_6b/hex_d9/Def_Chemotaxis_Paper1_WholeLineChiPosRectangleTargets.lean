-- Prove2me | Definitions.hex_6b.hex_d9.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleTargets
-- name    : Chemotaxis_Paper1_WholeLineChiPosRectangleTargets
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:34.736306+00:00
-- url     : https://prove2.me/theorems/6bd9645e-bf91-5f5a-8db9-4ed382dd166e
-- title:
--   Scalar targets and relaxation rates for a rectangle round
-- statement:
--   The floor and ceiling equilibrium residuals at height $x$ use the elliptic ceiling $M^\gamma$ and floor $\ell^\gamma$, respectively.
--   $$
--   \begin{aligned}
--   g_-(M,x)&=1-x^\alpha-\chi x^{m-1}(M^\gamma-x^\gamma),\\
--   g_+(\ell,x)&=x^\alpha-1-\chi x^{m-1}(x^\gamma-\ell^\gamma).
--   \end{aligned}
--   $$
--   A round with tolerance $\delta$ records strict-margin asymptotic targets $L_*$ and $A_*$ and finite-time targets $L$ and $A$. The stated ordering conditions include $\ell<L<L_*\le1$ and $1\le A_*$. The scalar relaxation rates are
--   $$
--   r_-=\frac{C g_-(M,L)}{L-C+1},\qquad r_+=\frac{A g_+(\ell,A)}{D-A+1}.
--   $$
--
--   The residuals measure the floor and ceiling margins at the proposed heights. The finite-time targets serve as the bounds passed to the next rectangle step, and the rates retain the full chemotactic power in the barrier calculation.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosRectangleTargets.lean, lines 24-500, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Residual in the floor equilibrium inequality with resolver ceiling
`M ^ p.γ`. -/
def chiPosFloorGap (p : CMParams) (M x : ℝ) : ℝ :=
  1 - x ^ p.α - p.χ * (x ^ (p.m - 1) * (M ^ p.γ - x ^ p.γ))
/-- Residual in the ceiling equilibrium inequality with resolver floor
`ell ^ p.γ`. -/
def chiPosCeilingGap (p : CMParams) (ell x : ℝ) : ℝ :=
  x ^ p.α - 1 - p.χ * (x ^ (p.m - 1) * (x ^ p.γ - ell ^ p.γ))
/-- All scalar data produced by one alternating rectangle round.  `Lraw` and
`Araw` are strict-margin asymptotic barrier targets; `L` and `A` are the
finite-time bounds passed to the contraction step. -/
structure ChiPosRectangleRoundTargets
    (p : CMParams) (ell M δ : ℝ) where
  L : ℝ
  Lraw : ℝ
  Araw : ℝ
  A : ℝ
  ell_lt_L : ell < L
  L_lt_Lraw : L < Lraw
  Lraw_le_one : Lraw ≤ 1
  one_le_Araw : 1 ≤ Araw
  Araw_lt_A : Araw < A
  A_lt_M : A < M
  floor_raw_margin : 0 < chiPosFloorGap p M Lraw
  floor_delta :
    1 - L ^ p.α ≤
      p.χ * (L ^ (p.m - 1) * (M ^ p.γ - L ^ p.γ)) + δ
  ceiling_raw_margin : 0 < chiPosCeilingGap p L Araw
  ceiling_delta :
    A ^ p.α - 1 ≤
      p.χ * (A ^ (p.m - 1) * (A ^ p.γ - L ^ p.γ)) + δ
  next_floor_margin : 0 < chiPosFloorGap p A L
  next_ceiling_margin : 0 < chiPosCeilingGap p L A
/-- Positive floor relaxation rate retaining the full `b ^ m` chemotactic
weight. -/
def chiPosRectangleFloorRate (p : CMParams) (M C L : ℝ) : ℝ :=
  C * chiPosFloorGap p M L / (L - C + 1)
/-- Positive ceiling relaxation rate retaining the full `a ^ m` chemotactic
weight. -/
def chiPosRectangleCeilingRate (p : CMParams) (ell A D : ℝ) : ℝ :=
  A * chiPosCeilingGap p ell A / (D - A + 1)
end Chemotaxis.Paper1
end
end


