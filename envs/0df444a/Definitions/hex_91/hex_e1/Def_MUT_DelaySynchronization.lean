-- Prove2me | Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
-- name    : MUT_DelaySynchronization
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:54:20.535517+00:00
-- url     : https://prove2.me/theorems/91e1dcbc-283b-560d-abef-9942fcf25fb9
-- title:
--   Internal clocks, physical delay equations, and trajectory stability
-- statement:
--   Multiple-delay trajectories are specified by their physical-time differential equations. For a scalar retarded equation, solutions have a continuous initial history and classical derivatives for positive times. Lyapunov, asymptotic and uniform exponential stability are defined in terms of all solution histories, independently of the characteristic roots or the desired stability inequality.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C18 and C18-L1/L2. The scalar delay stability boundary is Hayes' classical result, checked against J. Nishiguchi, Stability region and critical delay, arXiv:2109.10426v2, Theorem 2.1 and the spectral-stability discussion. https://arxiv.org/html/2109.10426v2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Filter
noncomputable section
namespace MindUploadingTheory
def MUT_MultiDelayPath {n : ℕ} {E Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : E → (Fin n → E) → Z → E) (τ : Fin n → ℝ)
    (u : ℝ → Z) (x : ℝ → E) : Prop :=
  Continuous x ∧ ∀ t : ℝ, 0 < t →
    HasDerivAt x (k • f (x t) (fun i => x (t-τ i)) (u t)) t
def MUT_ScalarDelaySolution (b τ : ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (-τ)) ∧
    ∀ t : ℝ, 0 < t → HasDerivAt x (-b*x (t-τ)) t
def MUT_DelayLyapunovStable (b τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ → ℝ, MUT_ScalarDelaySolution b τ x →
      (∀ s ∈ Set.Icc (-τ) 0, |x s| < δ) →
      ∀ t : ℝ, 0 ≤ t → |x t| < ε
def MUT_DelayAsymptoticallyStable (b τ : ℝ) : Prop :=
  MUT_DelayLyapunovStable b τ ∧
    ∀ x : ℝ → ℝ, MUT_ScalarDelaySolution b τ x →
      Tendsto x atTop (nhds 0)
def MUT_DelayExponentiallyStable (b τ : ℝ) : Prop :=
  ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧
    ∀ x : ℝ → ℝ, MUT_ScalarDelaySolution b τ x →
      ∀ H : ℝ, 0 ≤ H → (∀ s ∈ Set.Icc (-τ) 0, |x s| ≤ H) →
        ∀ t : ℝ, 0 ≤ t → |x t| ≤ M*H*Real.exp (-γ*t)
def MUT_DelayCharacteristic (b τ : ℝ) (z : ℂ) : ℂ :=
  z + (b : ℂ) * Complex.exp (-((τ : ℂ)*z))
end MindUploadingTheory


