-- Prove2me | Definitions.hex_ad.hex_79.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleSqueeze
-- name    : Chemotaxis_Paper1_WholeLineChiPosRectangleSqueeze
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:49.261465+00:00
-- url     : https://prove2.me/theorems/ad79b79f-8168-54f3-a3a7-ab9891a341bf
-- title:
--   Eventual whole-line rectangles and squeeze steps
-- statement:
--   A whole-line rectangle consists of a floor $\ell$, a ceiling $M$, and a starting time $T$, with $0<\ell<1<M$ and strictly positive floor and ceiling equilibrium residuals at $(M,\ell)$ and $(\ell,M)$. Its bounds hold for every $t\ge T$ and every $x\in\mathbb R$. A step with tolerance $\delta$ requires $\ell_{\mathrm{old}}\le\ell_{\mathrm{new}}$ and $M_{\mathrm{new}}\le M_{\mathrm{old}}$, and carries the floor budget
--   $$
--   1-\ell_{\mathrm{new}}^\alpha\le\chi\ell_{\mathrm{new}}^{m-1}\bigl(M_{\mathrm{old}}^\gamma-\ell_{\mathrm{new}}^\gamma\bigr)+\delta.
--   $$
--   The step also records a ceiling budget on $M_{\mathrm{new}}^\alpha-1$.
--
--   These definitions record uniform eventual bounds over the whole line and the scalar constraints on their tightening in one alternating barrier round.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosRectangleSqueeze.lean, lines 27-54, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6b.hex_d9.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleTargets
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventual whole-line rectangle with the strict scalar margins needed
to run another coupled barrier round. -/
structure ChiPosWholeLineRectangle
    (p : CMParams) (u : ℝ → ℝ → ℝ) where
  ell : ℝ
  M : ℝ
  start : ℝ
  ell_pos : 0 < ell
  ell_lt_one : ell < 1
  one_lt_M : 1 < M
  floor_margin : 0 < chiPosFloorGap p M ell
  ceiling_margin : 0 < chiPosCeilingGap p ell M
  bounds : ∀ t, start ≤ t → ∀ x, ell ≤ u t x ∧ u t x ≤ M
/-- The numerical data carried from one rectangle round to the next. -/
structure ChiPosWholeLineRectangleStep
    (p : CMParams) {u : ℝ → ℝ → ℝ} (δ : ℝ)
    (old new : ChiPosWholeLineRectangle p u) : Prop where
  ell_le : old.ell ≤ new.ell
  M_le : new.M ≤ old.M
  floor_budget :
    1 - new.ell ^ p.α ≤
      p.χ *
        (new.ell ^ (p.m - 1) * (old.M ^ p.γ - new.ell ^ p.γ)) + δ
  ceiling_budget :
    new.M ^ p.α - 1 ≤
      p.χ *
        (new.M ^ (p.m - 1) * (new.M ^ p.γ - new.ell ^ p.γ)) + δ
end Chemotaxis.Paper1
end
end


