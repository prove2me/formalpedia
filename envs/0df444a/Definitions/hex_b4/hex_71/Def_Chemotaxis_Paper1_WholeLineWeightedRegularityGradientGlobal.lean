-- Prove2me | Definitions.hex_b4.hex_71.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientGlobal
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityGradientGlobal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:36:50.616814+00:00
-- url     : https://prove2.me/theorems/b471a1a5-e296-5bc3-91ca-b437e95a5393
-- title:
--   Spatial Phase Normalization of Global Restart Segments
-- statement:
--   For $T\ge0$, a fixed spatial translation $\tau_d$ acts on each slice of a continuous trajectory in the space of bounded uniformly continuous functions on $\mathbb R$. For fixed model parameters and initial datum, let $h$ be the global time step, $n(t)$ the preferred segment index at time $t$, and $u_{n(t)}$ the corresponding restart datum. For wave speed $c$, define
--   $$
--   \sigma(t)=c\,n(t)h,\qquad \widetilde u_0(t)=\tau_{\sigma(t)}u_{n(t)}.
--   $$
--   The translated segment is the canonical mild fixed-point trajectory starting from this translated datum on the prescribed segment interval.
--
--   The shift removes the phase accumulated before the preferred restart, so the new segment starts with the traveling-wave phase normalized at its local time zero.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientGlobal.lean, lines 26-301, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_e7.hex_0e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQProfile
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Apply one fixed spatial translation to every slice of a compact BUC
trajectory. -/
def wholeLineBUCTrajectorySpatialTranslate
    {T : ℝ} (_hT : 0 ≤ T) (d : ℝ) (U : WholeLineBUCTrajectory T) :
    WholeLineBUCTrajectory T :=
  ⟨fun z => wholeLineBUCTranslate d (U z),
    wholeLineBUCTranslate_joint_continuous.comp
      ((continuous_const.prodMk U.continuous))⟩
@[simp] theorem wholeLineBUCTrajectorySpatialTranslate_apply
    {T : ℝ} (hT : 0 ≤ T) (d : ℝ) (U : WholeLineBUCTrajectory T)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineBUCTrajectorySpatialTranslate hT d U z).1 x =
      (U z).1 (x + d) := by
  rfl
/-- Spatial phase accumulated before the preferred global segment. -/
def wholeLineCauchyGlobalPreferredSpatialShift
    (p : CMParams) (u₀ : WholeLineBUC) (c t : ℝ) : ℝ :=
  c * ((wholeLineCauchyGlobalIndex p u₀ t : ℝ) *
    wholeLineCauchyGlobalStep p u₀)
/-- The preferred restart datum translated so that the global traveling-wave
phase is again normalized at zero. -/
def wholeLineCauchyGlobalPreferredTranslatedDatum
    (p : CMParams) (u₀ : WholeLineBUC) (c t : ℝ) : WholeLineBUC :=
  wholeLineBUCTranslate
    (wholeLineCauchyGlobalPreferredSpatialShift p u₀ c t)
    (wholeLineCauchyGlobalDatum p u₀
      (wholeLineCauchyGlobalIndex p u₀ t))
/-- Canonical fixed point issued from the phase-normalized preferred restart
datum. -/
def wholeLineCauchyGlobalPreferredTranslatedSegment
    (p : CMParams) (u₀ : WholeLineBUC) (c t : ℝ) :
    WholeLineBUCTrajectory (wholeLineCauchyGlobalSegmentTime p u₀) :=
  wholeLineCauchyBUCMildFixedPoint p
    (wholeLineCauchyGlobalClamp_pos p u₀).le
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
    (wholeLineCauchyGlobalPreferredTranslatedDatum p u₀ c t)
    (wholeLineCauchyGlobalSegmentTime_rate p u₀)
end Chemotaxis.Paper1
end
end


