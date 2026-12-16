-- Prove2me | Definitions.hex_5f.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQHistory
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQHistory
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:51.003298+00:00
-- url     : https://prove2.me/theorems/5fae6305-52e2-54d2-8b15-c9b6767a5c2a
-- title:
--   Cap-weighted flux and reaction histories
-- statement:
--   For a whole-line trajectory on $[0,T]$ and a bounded uniformly continuous reference profile, with $M,T,\eta\geq 0$ and $R,c,h,r\in\mathbb R$, define separate flux and shifted reaction histories by applying the conjugated spatial difference quotient to the corresponding moving-frame source expressions and multiplying by the square root of the cap weight. For either raw history $A_r$, define its extension by
--   $$
--   \widetilde A_r(s)=\begin{cases}A_r(\max\{0,s\}),&s<r,\\0,&s\geq r.\end{cases}
--   $$
--   Each extended history has a canonical realization in $L^2(\mathbb R)$ if its spatial square is integrable for every $s\in\mathbb R$.
--
--   The extension preserves the history on $[0,r)$, uses the initial slice when $s<0$ and $s<r$, and sets the terminal and later slices to zero.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQHistory.lean, lines 25-645, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_11.hex_ba.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Cap-weighted raw-DQ flux history before terminal-zero totalization. -/
def capWeightedCoMovingFluxRawDQBUCHistory
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (r s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
      (wholeLineBUCTranslate (c * r)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyGradientBUCIntegrand p hM hT Traj r s)
          (wholeLineCauchyGradientBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s))))
/-- Cap-weighted raw-DQ reaction history before terminal-zero totalization. -/
def capWeightedCoMovingReactionRawDQBUCHistory
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (r s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
      (wholeLineBUCTranslate (c * r)
        (wholeLineBUCPointwiseSub
          (wholeLineCauchyValueBUCIntegrand p hM hT Traj r s)
          (wholeLineCauchyValueBUCIntegrand p hM hT
            (wholeLineBUCTranslateTrajectory hT c W) r s))))
/-- Clamp the history time below by zero.  On the physical integration
window `[0,r)` this is definitionally the original history; before time zero
it is frozen at the integrable initial slice. -/
def capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (r s : ℝ) : WholeLineBUC :=
  if s < r then
    capWeightedCoMovingFluxRawDQBUCHistory
      p hM hT eta R c h heta Traj W r (max 0 s)
  else 0
def capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (r s : ℝ) : WholeLineBUC :=
  if s < r then
    capWeightedCoMovingReactionRawDQBUCHistory
      p hM hT eta R c h heta Traj W r (max 0 s)
  else 0
/-- Canonical `L²(ℝ)` realization of the clamped flux raw-DQ history. -/
def capWeightedCoMovingFluxRawDQL2History
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) (r : ℝ)
    (hF2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1 x ^ 2) volume)
    (s : ℝ) : WholeLineRealL2 :=
  if s < r then
    wholeLineRealL2Section
      (fun q x =>
        (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
          p hM hT eta R c h heta Traj W r q).1 x)
      (fun q =>
        (capWeightedCoMovingFluxRawDQBUCHistoryClampedIio
          p hM hT eta R c h heta Traj W r q).1.continuous.aestronglyMeasurable)
      hF2 s
  else 0
/-- Canonical `L²(ℝ)` realization of the clamped reaction raw-DQ history. -/
def capWeightedCoMovingReactionRawDQL2History
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) (r : ℝ)
    (hF2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
        p hM hT eta R c h heta Traj W r s).1 x ^ 2) volume)
    (s : ℝ) : WholeLineRealL2 :=
  if s < r then
    wholeLineRealL2Section
      (fun q x =>
        (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
          p hM hT eta R c h heta Traj W r q).1 x)
      (fun q =>
        (capWeightedCoMovingReactionRawDQBUCHistoryClampedIio
          p hM hT eta R c h heta Traj W r q).1.continuous.aestronglyMeasurable)
      hF2 s
  else 0
end Chemotaxis.Paper1
end
end


