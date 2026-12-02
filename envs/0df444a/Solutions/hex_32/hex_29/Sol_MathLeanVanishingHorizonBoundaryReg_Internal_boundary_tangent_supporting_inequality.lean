-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.boundary_tangent_supporting_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:32.080468+00:00
-- url     : https://prove2.me/submissions/c5cc387f-4a02-4c77-b055-bc96fa510f22

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z w n : Ambient d}
    (hn : IsBoundaryTangentNormal problem z n) (hw : w ∈ frontier problem.domain) :
    |⟪w - z, n⟫_ℝ| ≤ ‖w - z‖ ^ 2 / (2 * problem.ballRadius) := by
  obtain ⟨hr, _⟩ := problem.twoSidedBallCondition
  rcases hn with ⟨hz, hnorm, hIn, hOut⟩
  have hwD : w ∉ problem.domain := by
    exact Set.disjoint_left.1 ((disjoint_frontier_iff_isOpen).2 problem.isOpen_domain) hw
  have hwIn : w ∉ ball (z + problem.ballRadius • n) problem.ballRadius :=
    fun h ↦ hwD (hIn h)
  have hDclosure : closure problem.domain ⊆
      (ball (z - problem.ballRadius • n) problem.ballRadius)ᶜ := by
    apply closure_minimal
    · intro x hxD hxball
      exact (hOut hxball) hxD
    · exact isOpen_ball.isClosed_compl
  have hwOut : w ∉ ball (z - problem.ballRadius • n) problem.ballRadius :=
    hDclosure (frontier_subset_closure hw)
  have hInNorm : problem.ballRadius ≤ ‖(w - z) - problem.ballRadius • n‖ := by
    have hraw : problem.ballRadius ≤ ‖w - (z + problem.ballRadius • n)‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hwIn
    convert hraw using 1
    congr 1
    module
  have hOutNorm : problem.ballRadius ≤ ‖(w - z) + problem.ballRadius • n‖ := by
    have hraw : problem.ballRadius ≤ ‖w - (z - problem.ballRadius • n)‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hwOut
    convert hraw using 1
    congr 1
    module
  have hInSq : problem.ballRadius ^ 2 ≤
      ‖(w - z) - problem.ballRadius • n‖ ^ 2 := by
    nlinarith [norm_nonneg ((w - z) - problem.ballRadius • n)]
  have hOutSq : problem.ballRadius ^ 2 ≤
      ‖(w - z) + problem.ballRadius • n‖ ^ 2 := by
    nlinarith [norm_nonneg ((w - z) + problem.ballRadius • n)]
  rw [norm_sub_sq_real] at hInSq
  rw [norm_add_sq_real] at hOutSq
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    hnorm, mul_one] at hInSq hOutSq
  rw [abs_le]
  constructor
  · have hden : 0 < 2 * problem.ballRadius := mul_pos (by norm_num) hr
    calc
      -(‖w - z‖ ^ 2 / (2 * problem.ballRadius)) =
          (-‖w - z‖ ^ 2) / (2 * problem.ballRadius) := by ring
      _ ≤ ⟪w - z, n⟫_ℝ := (div_le_iff₀ hden).2 (by nlinarith [hOutSq])
  · exact (le_div_iff₀ (mul_pos (by norm_num) hr)).2 (by nlinarith [hInSq])
end MathLeanVanishingHorizonBoundaryReg.Internal
