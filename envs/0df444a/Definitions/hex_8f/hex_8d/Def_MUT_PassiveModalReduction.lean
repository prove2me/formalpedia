-- Prove2me | Definitions.hex_8f.hex_8d.Def_MUT_PassiveModalReduction
-- name    : MUT_PassiveModalReduction
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:30:26.25901+00:00
-- url     : https://prove2.me/theorems/8f8d8e9f-e832-593a-9c0d-b246a31daacb
-- title:
--   Passive mode solutions, linear output spaces, and required spatial dimension
-- statement:
--   A finite diagonal passive system is specified by positive decay rates and an explicit variation-of-constants integral. Initial states and continuous inputs have Euclidean bounds. Accuracy over a nonempty finite observation interval is the existence of an approximation in one fixed linear output space at each time. The mode count is the number of endpoint envelopes exceeding the tolerance. A two-branch model separately defines total input and a sum of local threshold-linear responses.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source B06 and B06-L1/L2. The exact finite passive modal width problem and nonlinear fibre criterion are explicit mathematical specifications. No full cable-PDE or biological minimum-dimension theorem is attributed to the cited experiments.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace MindUploadingTheory
def MUT_ModalSize {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, (x i)^2)
def MUT_ModalState {n : ℕ} (rates : Fin n → ℝ) (a : Fin n → ℝ)
    (u : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => Real.exp (-(rates i) * t) * a i +
    ∫ s in (0 : ℝ)..t, Real.exp (-(rates i) * (t-s)) * u s i
def MUT_ModalEnvelope (rates A B t : ℝ) : ℝ :=
  A * Real.exp (-rates*t) + (B/rates) * (1-Real.exp (-rates*t))
def MUT_ModalRadius (rates A B t₀ T : ℝ) : ℝ :=
  max (MUT_ModalEnvelope rates A B t₀) (MUT_ModalEnvelope rates A B T)
def MUT_HeadProjection {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i.val < k then x i else 0
def MUT_HeadSpace (n k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {x | ∃ i : Fin n, i.val < k ∧ x = Pi.single i 1}
def MUT_ModalAccuracy {n : ℕ} (rates : Fin n → ℝ) (A B t₀ T ε : ℝ)
    (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ a : Fin n → ℝ, MUT_ModalSize a ≤ A →
  ∀ u : ℝ → Fin n → ℝ, Continuous u →
  (∀ s ∈ Set.Icc (0 : ℝ) T, MUT_ModalSize (u s) ≤ B) →
  ∀ t ∈ Set.Icc t₀ T, ∃ z ∈ W, MUT_ModalSize (MUT_ModalState rates a u t - z) ≤ ε
def MUT_RequiredModalDimension {n : ℕ} (rates : Fin n → ℝ) (A B t₀ T ε : ℝ) : ℕ :=
  Set.ncard {i : Fin n | ε < MUT_ModalRadius (rates i) A B t₀ T}
def MUT_TwoBranchTotal (x : Fin 2 → ℝ) : ℝ := x 0 + x 1
def MUT_TwoBranchActive (x : Fin 2 → ℝ) : ℝ :=
  max 0 (x 0 - 1/2) + max 0 (x 1 - 1/2)
end MindUploadingTheory


