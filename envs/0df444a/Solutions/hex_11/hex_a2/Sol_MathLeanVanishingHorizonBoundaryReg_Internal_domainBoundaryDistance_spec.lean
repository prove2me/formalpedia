-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.domainBoundaryDistance_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:20:48.510958+00:00
-- url     : https://prove2.me/submissions/d6619167-7483-4a43-a60e-c3b22644cd4f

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
    (problem : BoundaryProblem params) :
    LipschitzWith 1 (boundaryDistance problem) ∧
      (∀ x ∈ problem.domain, 0 < boundaryDistance problem x) ∧
      (∀ x ∈ frontier problem.domain, boundaryDistance problem x = 0) := by
  have hcompl : problem.domainᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hdomain_univ : problem.domain = Set.univ := Set.compl_empty_iff.mp h
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
    apply NormedSpace.unbounded_univ ℝ (Ambient d)
    rw [← hdomain_univ]
    exact problem.isBounded_domain
  refine ⟨?_, ?_, ?_⟩
  · exact Metric.lipschitz_infDist_pt problem.domainᶜ
  · intro x hx
    rw [boundaryDistance]
    exact (problem.isOpen_domain.isClosed_compl.notMem_iff_infDist_pos hcompl).mp
      (by simpa using hx)
  · intro x hx
    rw [boundaryDistance]
    apply Metric.infDist_zero_of_mem_closure
    rw [← frontier_compl] at hx
    exact frontier_subset_closure hx
end MathLeanVanishingHorizonBoundaryReg.Internal
