-- Prove2me | Definitions.hex_be.hex_3d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTranslate
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTranslate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:44.768748+00:00
-- url     : https://prove2.me/theorems/be3d0364-532a-58e4-b218-2e6446dacb80
-- title:
--   Spatial translation and translating trajectories
-- statement:
--   For $a\in\mathbb R$ and $u\in BUC(\mathbb R)$, spatial translation is defined by
--   $$
--   (\tau_a u)(x)=u(x+a),\qquad x\in\mathbb R.
--   $$
--   An auxiliary continuity result states that for each fixed $u$, the map $a\mapsto\tau_a u$ is continuous in the supremum norm. For $T\ge0$ and $c\in\mathbb R$, the translating trajectory on $[0,T]$ is the continuous path $t\mapsto\tau_{-ct}u$.
--
--   Translation provides the spatial change of frame on profiles, and continuity in the shift makes the profile translated at constant speed a trajectory in the same function space.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityBUCTranslate.lean, lines 11-52, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_71.hex_38.Def_Chemotaxis_Paper1_WholeLineCauchyBUC
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineBUCTranslate (a : ℝ) (u : WholeLineBUC) : WholeLineBUC :=
  wholeLineBUCOfUniformBound
    (fun x => u.1 (x + a))
    (u.2.comp (uniformContinuous_id.add uniformContinuous_const))
    ‖u‖ (fun x => WholeLineBUC.abs_apply_le_norm u (x + a))
@[simp] theorem wholeLineBUCTranslate_apply
    (a : ℝ) (u : WholeLineBUC) (x : ℝ) :
    (wholeLineBUCTranslate a u).1 x = u.1 (x + a) := rfl
theorem wholeLineBUCTranslate_continuous (u : WholeLineBUC) :
    Continuous (fun a : ℝ => wholeLineBUCTranslate a u) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff]
  intro eps heps
  have hu : UniformContinuous (u.1 : ℝ → ℝ) := u.2
  rw [Metric.uniformContinuous_iff] at hu
  obtain ⟨delta, hdelta, hmod⟩ := hu (eps / 2) (by linarith)
  refine ⟨delta, hdelta, ?_⟩
  intro b hab
  have hle : dist (wholeLineBUCTranslate b u).1
      (wholeLineBUCTranslate a u).1 ≤ eps / 2 := by
    rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
    intro x
    change dist (u.1 (x + b)) (u.1 (x + a)) ≤ eps / 2
    exact (hmod (by simpa [Real.dist_eq] using hab)).le
  exact hle.trans_lt (by linarith)
def wholeLineBUCTranslateTrajectory
    {T : ℝ} (_hT : 0 ≤ T) (c : ℝ) (u : WholeLineBUC) :
    WholeLineBUCTrajectory T :=
  ⟨fun z => wholeLineBUCTranslate (-c * z.1) u,
    (wholeLineBUCTranslate_continuous u).comp (by fun_prop)⟩
@[simp] theorem wholeLineBUCTranslateTrajectory_apply
    {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (u : WholeLineBUC)
    (z : Set.Icc (0 : ℝ) T) (x : ℝ) :
    (wholeLineBUCTranslateTrajectory hT c u z).1 x =
      u.1 (x - c * z.1) := by
  simp [wholeLineBUCTranslateTrajectory]
  congr 1
end Chemotaxis.Paper1
end
end


