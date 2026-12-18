-- Prove2me | Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
-- name    : DecompCommonAgency_HasRightDerivAt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:07.021424+00:00
-- url     : https://prove2.me/theorems/50b24b58-42de-5a74-9f06-56bfe8ff8555
-- title:
--   One-sided derivatives and envelope regularity
-- statement:
--   Relations for the one-sided derivatives, attained envelopes, absolute continuity, and equi-Lipschitz families used in Online Appendix E.
-- source:
--   arXiv:2604.23971v1, Online Appendix E, pp. 1--3 (PDF 48--50)

import Mathlib

/-! Online Appendix E: one-sided derivatives and upper envelopes. -/

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology

universe uX uJ

/-- Right derivative, written directly as the right-hand difference-quotient limit. -/
def HasRightDerivAt (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (f (x + h) - f x) / h) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Left derivative, using a positive increment as in footnote 16. -/
def HasLeftDerivAt (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (f x - f (x - h)) / h) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- `V(t)=sup_x f(x,t)=f(x*(t),t)`, with the supremum attained. -/
def IsAttainedEnvelope {X : Type uX} (f : X → ℝ → ℝ) (xstar : ℝ → X)
    (V : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, V t = f (xstar t) t ∧ ∀ x, f x t ≤ V t

/-- A function `g` is the attained pointwise maximum of the family `f`. -/
def IsPointwiseMax {J : Type uJ} (f : J → ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∃ j, g x = f j x ∧ ∀ k, f k x ≤ g x

/-- The absolute-continuity and derivative-bound conclusions of Lemma 4. -/
def EnvelopeRegularity (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval g a b ∧
  (∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
    (∀ x ∈ Icc a b, 0 ≤ h x) ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), |deriv g x| ≤ h x)

/-- Equi-Lipschitzness on the source interval. -/
def EquiLipschitzOn {J : Type uJ} (f : J → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ L : NNReal, ∀ j, LipschitzOnWith L (f j) (Icc a b)

end DecompCommonAgency


