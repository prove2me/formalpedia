-- Prove2me | Definitions.hex_84.hex_db.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalRectangle
-- name    : Chemotaxis_Paper1_WholeLineChiPosSupercriticalRectangle
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:51.941947+00:00
-- url     : https://prove2.me/theorems/84dbcdcb-57a0-5f0e-93b6-485490d56b09
-- title:
--   Supercritical rectangle targets and the floor reserve
-- statement:
--   The supercritical construction defines the chemotactic exponent $q$, the exponent gap $d$, the floor monotonicity threshold $x_*$, and the lower reserve $R(M)$ by
--   $$
--   q=m+\gamma-1,\qquad d=\alpha-q,\qquad x_*=\left(\frac{\chi q}{\alpha}\right)^{1/d},\qquad R(M)=1-\chi M^\gamma.
--   $$
--   The augmented round targets retain the ordinary rectangle targets at tolerance $\delta$ and require $x_*<L$ and $g_-(M,L_*)<R(M)$, where $L$ and $L_*$ are the finite and asymptotic floor targets. The augmented whole-line rectangle retains the ordinary eventual bounds and strict margins and additionally requires $M^\alpha<2$.
--
--   The threshold separates the region where the floor residual is strictly decreasing from the lower region controlled by the reserve. The extra ceiling restriction is the invariant used to keep this reserve positive in the supercritical rectangle construction.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosSupercriticalRectangle.lean, lines 22-763, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ad.hex_79.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleSqueeze
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
/-- The exponent `q = m + γ - 1` appearing in the chemotactic power. -/
def chiPosSupercriticalQ (p : CMParams) : ℝ := p.m + p.γ - 1
/-- The positive exponent gap `α - q`. -/
def chiPosSupercriticalD (p : CMParams) : ℝ :=
  p.α - chiPosSupercriticalQ p
/-- The point above which the supercritical floor residual is strictly
decreasing. -/
def chiPosSupercriticalFloorThreshold (p : CMParams) : ℝ :=
  (p.χ * chiPosSupercriticalQ p / p.α) ^
    (1 / chiPosSupercriticalD p)
/-- Uniform lower reserve for the floor residual below its monotonicity
threshold. -/
def chiPosSupercriticalFloorReserve (p : CMParams) (M : ℝ) : ℝ :=
  1 - p.χ * M ^ p.γ
/-- Ordinary rectangle targets supplemented by the floor-reserve information
needed on the non-monotone part below the threshold. -/
structure ChiPosSupercriticalRectangleRoundTargets
    (p : CMParams) (ell M δ : ℝ)
    extends ChiPosRectangleRoundTargets p ell M δ where
  threshold_lt_L : chiPosSupercriticalFloorThreshold p < L
  floor_raw_margin_lt_reserve :
    chiPosFloorGap p M Lraw < chiPosSupercriticalFloorReserve p M
/-- A supercritical rectangle is an ordinary strict-margin rectangle together
with the invariant that keeps the floor reserve positive. -/
structure ChiPosWholeLineSupercriticalRectangle
    (p : CMParams) (u : ℝ → ℝ → ℝ)
    extends ChiPosWholeLineRectangle p u where
  M_rpow_alpha_lt_two : M ^ p.α < 2
end Chemotaxis.Paper1
end
end


