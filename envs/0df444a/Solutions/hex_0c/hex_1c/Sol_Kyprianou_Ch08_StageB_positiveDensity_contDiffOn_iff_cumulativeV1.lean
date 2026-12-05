-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveDensity_contDiffOn_iff_cumulativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:42.743681+00:00
-- url     : https://prove2.me/submissions/9e653146-1f86-4150-a5e9-552fafa54a9a

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem solution
    (U R : ℝ → ℝ) (n : ℕ)
    (hD : ∀ x > 0, HasDerivAt U (R x) x) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) U (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n R (Ioi (0 : ℝ)) := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  have hup : DifferentiableOn ℝ U (Ioi (0 : ℝ)) :=
    fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
  have hNot : (n : ℕ∞ω) ≠ ω := by simp
  have hE : EqOn (deriv U) R (Ioi (0 : ℝ)) := fun x hx => (hD x hx).deriv
  exact ⟨fun h => h.2.2.congr (fun x hx => (hE hx).symm),
    fun h => ⟨hup, fun hz => (hNot hz).elim, h.congr (fun x hx => hE hx)⟩⟩
