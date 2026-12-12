-- Prove2me | Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
-- name    : MUT_JointEnvironmentShift
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:23:26.237733+00:00
-- url     : https://prove2.me/theorems/c845184f-3b3a-5271-a46e-e479e076e175
-- title:
--   Finite joint-law transport plans and risk certificates
-- statement:
--   A nonnegative transport table has the nominal law as row sums and a metric transportation budget. Column sums form the shifted joint law. A dual certificate uses a nonnegative transportation multiplier and row potentials dominating every destination loss. Risk is evaluated on the whole input-response outcome space.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A24: finite metric support with arbitrary real loss and radius at least zero; finite support ensures integrability and attained transportation optima.

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Prod

open scoped BigOperators
noncomputable section
namespace MindUploadingTheory

def FiniteShiftPlan {X : Type} [Fintype X] [MetricSpace X]
    (p : X → ℝ) (rho : ℝ) (g : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ g x y) ∧
  (∀ x, ∑ y, g x y = p x) ∧
  (∑ x, ∑ y, g x y * dist x y) ≤ rho

def shiftPlanOutput {X : Type} [Fintype X] (g : X → X → ℝ) (y : X) : ℝ :=
  ∑ x, g x y

def shiftPlanRisk {X : Type} [Fintype X] (g : X → X → ℝ) (loss : X → ℝ) : ℝ :=
  ∑ x, ∑ y, g x y * loss y

def FiniteJointShift {X : Type} [Fintype X] [MetricSpace X]
    (p q : X → ℝ) (rho : ℝ) : Prop :=
  IsFiniteLaw q ∧ ∃ g : X → X → ℝ,
    FiniteShiftPlan p rho g ∧ shiftPlanOutput g = q

def ShiftDualFeasible {X : Type} [Fintype X] [MetricSpace X]
    (loss : X → ℝ) (lambda : ℝ) (phi : X → ℝ) : Prop :=
  0 ≤ lambda ∧ ∀ x y, loss y ≤ phi x + lambda * dist x y

def shiftDualRisk {X : Type} [Fintype X]
    (p : X → ℝ) (rho lambda : ℝ) (phi : X → ℝ) : ℝ :=
  lambda * rho + ∑ x, p x * phi x

end MindUploadingTheory


