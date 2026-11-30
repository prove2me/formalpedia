-- Prove2me | solution 1 for ProbabilityTheory.IsGaussianProcess.iIndepFun_u0027__u0027__p2m_9874f6764215
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:28:20.387293+00:00
-- url     : https://prove2.me/submissions/3345390e-a89b-4535-bbca-a1df939e2828

import Theorems.hex_d2.hex_43.Thm_ProbabilityTheory_IsGaussianProcess_indepFun_u0027__u0027__p2m_81e19aad3376
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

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

theorem solution {S : T → Type*}
    {X : (t : T) → (s : S t) → Ω → ℝ}
    (h : IsGaussianProcess (fun (p : (t : T) × S t) ω ↦ X p.1 p.2 ω) P)
    (hX : ∀ t s, Measurable (X t s))
    (h' : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ (s₁ : S t₁) (s₂ : S t₂), cov[X t₁ s₁, X t₂ s₂; P] = 0) :
    ProbabilityTheory.iIndepFun (fun t ω s ↦ X t s ω) P :=
  h.iIndepFun_of_covariance_inner (fun t s ↦ (hX t s).aemeasurable) fun _ _ h'' _ _ _ _ ↦ by
    simp [mul_comm, covariance_const_mul_left, covariance_const_mul_right, h' _ _ h'']
