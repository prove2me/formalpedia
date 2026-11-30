-- Prove2me | solution 2 for ProbabilityTheory.IsGaussianProcess.iIndepFun_u0027__u0027__p2m_9874f6764215
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:10:04.681606+00:00
-- url     : https://prove2.me/submissions/9bb9901a-e823-41ed-897c-923973274268

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic


/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!
# Gaussian processes

-/


open MeasureTheory InnerProductSpace Finset
open scoped ENNReal NNReal RealInnerProductSpace

open ProbabilityTheory

variable {S T Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : T → Ω → E}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [SecondCountableTopology E]

theorem _root_.solution {S : T → Type*}
    {X : (t : T) → (s : S t) → Ω → ℝ}
    (h : IsGaussianProcess (fun (p : (t : T) × S t) ω ↦ X p.1 p.2 ω) P)
    (hX : ∀ t s, Measurable (X t s))
    (h' : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ (s₁ : S t₁) (s₂ : S t₂), cov[X t₁ s₁, X t₂ s₂; P] = 0) :
    ProbabilityTheory.iIndepFun (fun t ω s ↦ X t s ω) P  := by
  exact h.iIndepFun_of_covariance_eq_zero (fun t s => (hX t s).aemeasurable) h'


