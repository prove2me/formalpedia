-- Prove2me | Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
-- name    : MUT_ControlViability
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:43:59.129517+00:00
-- url     : https://prove2.me/theorems/b0a5c24d-6558-5666-aa88-dcdc18ede8ef
-- title:
--   Continuous-control trajectories, viability, finite-time reachability, and actuator limits
-- statement:
--   Classical controlled trajectories are defined on closed nonnegative time intervals or the nonnegative half-line by within derivatives, with continuous inputs. Viability requires one infinite trajectory staying in the safe set. Reachability uses one finite trajectory ending in the target set; the finite horizon is nonnegative. Global well-posedness is an explicit reusable condition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C02 and C02-L1/L2. The selected class is continuous open-loop controls on real normed vector spaces with global well-posedness. The coordinate-change conditions are sufficient conditions proved from derivatives, not an assumed correspondence of complete trajectories.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Homeomorph.Defs
noncomputable section
namespace MindUploadingTheory
def MUT_ControlPathOn {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : E → U → E) (u : ℝ → U) (x : ℝ → E)
    (S : Set ℝ) : Prop :=
  ContinuousOn u S ∧ ContinuousOn x S ∧
    ∀ t ∈ S, HasDerivWithinAt x (f (x t) (u t)) S t
def MUT_ControlWellPosed {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : E → U → E) : Prop :=
  ∀ u : ℝ → U, ContinuousOn u (Set.Ici 0) → ∀ b : E,
    ∃ x : ℝ → E, x 0 = b ∧ MUT_ControlPathOn f u x (Set.Ici 0) ∧
      ∀ y : ℝ → E, y 0 = b → MUT_ControlPathOn f u y (Set.Ici 0) →
        ∀ t : ℝ, 0 ≤ t → y t = x t
def MUT_ViabilityKernel {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : E → U → E) (K : Set E) : Set E :=
  {b | ∃ u : ℝ → U, ∃ x : ℝ → E, x 0 = b ∧
    MUT_ControlPathOn f u x (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ K}
def MUT_ReachAt {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : E → U → E) (G : Set E) (T : ℝ) : Set E :=
  {b | 0 ≤ T ∧ ∃ u : ℝ → U, ∃ x : ℝ → E, x 0 = b ∧
    MUT_ControlPathOn f u x (Set.Icc 0 T) ∧ x T ∈ G}
def MUT_ReachableInitial {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : E → U → E) (G : Set E) : Set E :=
  {b | ∃ T : ℝ, b ∈ MUT_ReachAt f G T}
def MUT_BoundedActuator (v : ℝ) : ℝ → {u : ℝ // |u| ≤ v} → ℝ :=
  fun _ u => u.val
end MindUploadingTheory


