-- Prove2me | Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
-- name    : MUT_ShortTermSynapse
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:25:48.450107+00:00
-- url     : https://prove2.me/theorems/5de64869-f719-5e5f-9469-d74409374489
-- title:
--   Event dynamics, behavioral equivalence, and reset measurements for a depressing synapse
-- statement:
--   A scalar resource recovers exponentially between spikes and is multiplied by one minus the release fraction at a spike. A list of strictly positive interspike intervals yields all pulse amplitudes, including the first. Four scalar readouts comprise the original first response, a fully reset first response, and reset paired-pulse responses at delays d and 2d. Exact reset to resource one is an intervention convention.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source B05, including B05-L1/L2. The depletion-only event model is fixed explicitly; the exact recovery formula and continuous-measurement lower bound are derived exercises, not attributed to the original physiological experiment.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
structure MUT_STPParameter where
  weight : ℝ
  release : ℝ
  recovery : ℝ
  initial : ℝ
def MUT_STPValid (p : MUT_STPParameter) : Prop :=
  0 ≤ p.weight ∧ 0 ≤ p.release ∧ p.release ≤ 1 ∧
  0 < p.recovery ∧ 0 ≤ p.initial ∧ p.initial ≤ 1
def MUT_STPAmplitude (p : MUT_STPParameter) (r : ℝ) : ℝ := p.weight * p.release * r
def MUT_STPNext (p : MUT_STPParameter) (r d : ℝ) : ℝ :=
  1 - (1 - (1 - p.release) * r) * Real.exp (-d / p.recovery)
def MUT_STPTrainFrom (p : MUT_STPParameter) (r : ℝ) : List ℝ → List ℝ
  | [] => [MUT_STPAmplitude p r]
  | d :: ds => MUT_STPAmplitude p r :: MUT_STPTrainFrom p (MUT_STPNext p r d) ds
def MUT_STPBehaviorEquivalent (p q : MUT_STPParameter) : Prop :=
  ∀ ds : List ℝ, (∀ d ∈ ds, 0 < d) →
    MUT_STPTrainFrom p p.initial ds = MUT_STPTrainFrom q q.initial ds
def MUT_STPReadout (p : MUT_STPParameter) (d : ℝ) : Fin 4 → ℝ :=
  ![MUT_STPAmplitude p p.initial, MUT_STPAmplitude p 1,
    MUT_STPAmplitude p (MUT_STPNext p 1 d),
    MUT_STPAmplitude p (MUT_STPNext p 1 (2*d))]
def MUT_STPKnownWeightReadout (p : MUT_STPParameter) (d : ℝ) : Fin 3 → ℝ :=
  ![MUT_STPAmplitude p p.initial, MUT_STPAmplitude p 1,
    MUT_STPAmplitude p (MUT_STPNext p 1 d)]
def MUT_STPInterior : Set (Fin 4 → ℝ) :=
  {v | 0 < v 0 ∧ 0 < v 1 ∧ v 1 < 1 ∧ 0 < v 2 ∧ 0 < v 3 ∧ v 3 < 1}
def MUT_STPKnownWeightInterior : Set (Fin 3 → ℝ) :=
  {v | 0 < v 0 ∧ v 0 < 1 ∧ 0 < v 1 ∧ 0 < v 2 ∧ v 2 < 1}
end MindUploadingTheory


