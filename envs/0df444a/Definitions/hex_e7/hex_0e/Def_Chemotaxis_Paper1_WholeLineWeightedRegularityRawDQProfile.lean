-- Prove2me | Definitions.hex_e7.hex_0e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQProfile
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQProfile
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:58.897226+00:00
-- url     : https://prove2.me/theorems/e70e1b80-c8d4-56a5-a9fc-ddc9ca52ad6e
-- title:
--   Cap-weighted quotient in a moving frame
-- statement:
--   Let $T,\eta\geq 0$ and $R,c,h\in\mathbb R$. For the extended trajectory $u$ and a bounded uniformly continuous reference profile $W$, define the scalar profile
--   $$
--   P(s,x)=\sqrt{w_{\eta,R}(x)}\,Q_{\eta,h}\bigl(u(s,\cdot+cs)-W\bigr)(x).
--   $$
--   The bundle defines the corresponding history with values in the bounded uniformly continuous functions on $\mathbb R$. Its auxiliary facts assert that translation is jointly continuous in the shift and the profile in the uniform norm, and that evaluation of the history at each $s,x\in\mathbb R$ gives the displayed scalar value.
--
--   The two realizations express the same cap-weighted perturbation quotient in forms suited to uniform-norm continuity and pointwise spatial integration.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQProfile.lean, lines 19-82, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_11.hex_ba.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityActualL2History
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The cap-weighted conjugated raw quotient of the co-moving perturbation. -/
def capWeightedCoMovingRawDQScalar
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (s x : ℝ) : ℝ :=
  capWeightSqrt eta R x *
    rawSpatialDifferenceQuotient eta h (fun y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x
/-- Translation is jointly continuous in the shift and the BUC profile. -/
theorem wholeLineBUCTranslate_joint_continuous :
    Continuous (fun q : ℝ × WholeLineBUC =>
      wholeLineBUCTranslate q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, u⟩
  rw [Metric.continuousAt_iff]
  intro eps heps
  obtain ⟨da, hda, hshift⟩ :=
    (Metric.continuousAt_iff.mp
      (wholeLineBUCTranslate_continuous u).continuousAt)
      (eps / 2) (by linarith)
  refine ⟨min da (eps / 2), lt_min hda (by linarith), ?_⟩
  rintro ⟨b, v⟩ hbv
  have hbv' : max (dist b a) (dist v u) < min da (eps / 2) := by
    simpa only [Prod.dist_eq] using hbv
  have hb : dist b a < da :=
    lt_of_le_of_lt (le_max_left _ _) (hbv'.trans_le (min_le_left _ _))
  have hv : dist v u < eps / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (hbv'.trans_le (min_le_right _ _))
  calc
    dist (wholeLineBUCTranslate b v) (wholeLineBUCTranslate a u) ≤
        dist (wholeLineBUCTranslate b v) (wholeLineBUCTranslate b u) +
          dist (wholeLineBUCTranslate b u) (wholeLineBUCTranslate a u) :=
      dist_triangle _ _ _
    _ < eps / 2 + eps / 2 :=
      add_lt_add
        ((wholeLineBUCTranslate_dist_le_prime b v u).trans_lt hv)
        (hshift hb)
    _ = eps := by ring
/-- BUC-valued realization of the canonical cap-weighted raw quotient. -/
def capWeightedCoMovingRawDQBUCHistory
    {T : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (s : ℝ) : WholeLineBUC :=
  capWeightSqrtMulBUC eta R heta
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h
      (wholeLineBUCPointwiseSub
        (wholeLineBUCTranslate (c * s)
          (wholeLineBUCTrajectoryExtend hT Traj s)) W))
@[simp] theorem capWeightedCoMovingRawDQBUCHistory_apply
    {T s x : ℝ} (hT : 0 ≤ T) (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC) :
    (capWeightedCoMovingRawDQBUCHistory
      hT eta R c h heta Traj W s).1 x =
      capWeightedCoMovingRawDQScalar hT eta R c h Traj W s x := by
  simp only [capWeightedCoMovingRawDQBUCHistory,
    capWeightSqrtMulBUC_apply,
    wholeLineBUCRawSpatialDifferenceQuotientCLM_coe,
    capWeightedCoMovingRawDQScalar]
  congr 1
end Chemotaxis.Paper1
end
end


