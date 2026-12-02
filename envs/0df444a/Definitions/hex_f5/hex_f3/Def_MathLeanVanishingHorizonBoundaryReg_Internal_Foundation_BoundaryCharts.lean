-- Prove2me | Definitions.hex_f5.hex_f3.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_BoundaryCharts
-- name    : MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_BoundaryCharts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T16:22:23.266566+00:00
-- url     : https://prove2.me/theorems/f5f30593-55d8-58d2-88e2-2081bcb50c71
-- title:
--   Boundary Charts
-- statement:
--   Definitions and structural lemmas for Boundary Charts, from Philipp Svinger (philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Boundary regularity for nonlocal operators with vanishing horizon development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/BoundaryCharts.lean

import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
import Mathlib.MeasureTheory.Group.Prod
import Theorems.hex_03.hex_5f.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_normalCoordinates_apply
attribute [local simp] MathLeanVanishingHorizonBoundaryReg.Internal.normalCoordinates_apply


set_option autoImplicit true
open Filter Metric MeasureTheory Set Topology
open scoped InnerProductSpace
namespace MathLeanVanishingHorizonBoundaryReg.Internal
noncomputable def signedBoundaryDistance {d : ℕ}
    (D : Set (Ambient d)) (x : Ambient d) : ℝ :=
  infDist x Dᶜ - infDist x D
lemma continuous_signedBoundaryDistance {d : ℕ} (D : Set (Ambient d)) :
    Continuous (signedBoundaryDistance D) := by
  exact (Metric.continuous_infDist_pt Dᶜ).sub (Metric.continuous_infDist_pt D)
lemma boundaryProblem_domain_nonempty {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) : problem.domain.Nonempty :=
  problem.isConnected_domain.nonempty
lemma boundaryProblem_compl_nonempty {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) : problem.domainᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hdomain : problem.domain = Set.univ := Set.compl_empty_iff.mp h
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
  apply NormedSpace.unbounded_univ ℝ (Ambient d)
  rw [← hdomain]
  exact problem.isBounded_domain
lemma signedBoundaryDistance_pos_of_mem {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {x : Ambient d} (hx : x ∈ problem.domain) :
    0 < signedBoundaryDistance problem.domain x := by
  rw [signedBoundaryDistance, Metric.infDist_zero_of_mem hx, sub_zero]
  exact (problem.isOpen_domain.isClosed_compl.notMem_iff_infDist_pos
    (boundaryProblem_compl_nonempty problem)).mp (by simpa using hx)
lemma signedBoundaryDistance_neg_of_mem_interior_compl {d : ℕ}
    {params : OperatorParameters d} (problem : BoundaryProblem params) {x : Ambient d}
    (hx : x ∈ interior problem.domainᶜ) :
    signedBoundaryDistance problem.domain x < 0 := by
  rw [signedBoundaryDistance, Metric.infDist_zero_of_mem (interior_subset hx), zero_sub,
    neg_lt_zero]
  exact (Metric.infDist_pos_iff_notMem_closure
    (boundaryProblem_domain_nonempty problem)).mp <| by
      simpa [interior_compl] using hx
lemma mem_frontier_of_signedBoundaryDistance_eq_zero {d : ℕ}
    {params : OperatorParameters d} (problem : BoundaryProblem params) {x : Ambient d}
    (hx : signedBoundaryDistance problem.domain x = 0) :
    x ∈ frontier problem.domain := by
  have hD := boundaryProblem_domain_nonempty problem
  have hDc := boundaryProblem_compl_nonempty problem
  rw [frontier_eq_closure_inter_closure]
  by_cases hmem : x ∈ problem.domain
  · refine ⟨subset_closure hmem, ?_⟩
    apply (Metric.mem_closure_iff_infDist_zero hDc).2
    rw [signedBoundaryDistance, Metric.infDist_zero_of_mem hmem, sub_zero] at hx
    exact hx
  · refine ⟨?_, subset_closure hmem⟩
    apply (Metric.mem_closure_iff_infDist_zero hD).2
    rw [signedBoundaryDistance, Metric.infDist_zero_of_mem hmem, sub_eq_zero] at hx
    exact hx.symm
lemma normal_chart_upper_mem {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z n : Ambient d}
    (hn : IsBoundaryTangentNormal problem z n)
    (p : (ℝ ∙ n).orthogonal) (hp : ‖p‖ < problem.ballRadius / 64) :
    z + (p : Ambient d) + (problem.ballRadius / 16) • n ∈ problem.domain := by
  obtain ⟨hr, _⟩ := problem.twoSidedBallCondition
  apply hn.2.2.1
  rw [Metric.mem_ball, dist_eq_norm]
  have hvec : z + (p : Ambient d) + (problem.ballRadius / 16) • n -
      (z + problem.ballRadius • n) =
      (p : Ambient d) + (problem.ballRadius / 16 - problem.ballRadius) • n := by
    module
  rw [hvec]
  have horth : inner ℝ (p : Ambient d) n = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.property
  have hsq : ‖(p : Ambient d) +
      (problem.ballRadius / 16 - problem.ballRadius) • n‖ ^ 2 =
      ‖p‖ ^ 2 + (problem.ballRadius / 16 - problem.ballRadius) ^ 2 := by
    rw [norm_add_sq_real]
    simp [real_inner_smul_right, horth, hn.2.1, norm_smul, Real.norm_eq_abs]
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  rw [hsq]
  nlinarith [norm_nonneg p]
lemma normal_chart_lower_mem_compl_interior {d : ℕ}
    {params : OperatorParameters d} (problem : BoundaryProblem params) {z n : Ambient d}
    (hn : IsBoundaryTangentNormal problem z n)
    (p : (ℝ ∙ n).orthogonal) (hp : ‖p‖ < problem.ballRadius / 64) :
    z + (p : Ambient d) - (problem.ballRadius / 16) • n ∈
      interior problem.domainᶜ := by
  have hball : ball (z - problem.ballRadius • n) problem.ballRadius ⊆
      interior problem.domainᶜ := by
    exact isOpen_ball.subset_interior_iff.mpr hn.2.2.2
  apply hball
  obtain ⟨hr, _⟩ := problem.twoSidedBallCondition
  rw [Metric.mem_ball, dist_eq_norm]
  have hvec : z + (p : Ambient d) - (problem.ballRadius / 16) • n -
      (z - problem.ballRadius • n) =
      (p : Ambient d) + (problem.ballRadius - problem.ballRadius / 16) • n := by
    module
  rw [hvec]
  have horth : inner ℝ (p : Ambient d) n = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.property
  have hsq : ‖(p : Ambient d) +
      (problem.ballRadius - problem.ballRadius / 16) • n‖ ^ 2 =
      ‖p‖ ^ 2 + (problem.ballRadius - problem.ballRadius / 16) ^ 2 := by
    rw [norm_add_sq_real]
    simp [real_inner_smul_right, horth, hn.2.1, norm_smul, Real.norm_eq_abs]
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  rw [hsq]
  nlinarith [norm_nonneg p]
lemma exists_boundary_graph_height {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z n : Ambient d}
    (hn : IsBoundaryTangentNormal problem z n)
    (p : (ℝ ∙ n).orthogonal) (hp : ‖p‖ < problem.ballRadius / 64) :
    ∃ t ∈ Set.Icc (-(problem.ballRadius / 16)) (problem.ballRadius / 16),
      z + (p : Ambient d) + t • n ∈ frontier problem.domain := by
  let F : ℝ → ℝ := fun t ↦ signedBoundaryDistance problem.domain
    (z + (p : Ambient d) + t • n)
  have hF : Continuous F := (continuous_signedBoundaryDistance problem.domain).comp <| by
    fun_prop
  have hlower : F (-(problem.ballRadius / 16)) < 0 := by
    apply signedBoundaryDistance_neg_of_mem_interior_compl problem
    convert normal_chart_lower_mem_compl_interior problem hn p hp using 1 ; module
  have hupper : 0 < F (problem.ballRadius / 16) :=
    signedBoundaryDistance_pos_of_mem problem (normal_chart_upper_mem problem hn p hp)
  have hinterval : -(problem.ballRadius / 16) ≤ problem.ballRadius / 16 := by
    obtain ⟨hr, _⟩ := problem.twoSidedBallCondition
    linarith
  have hzero : (0 : ℝ) ∈ Set.Icc (F (-(problem.ballRadius / 16)))
      (F (problem.ballRadius / 16)) := ⟨hlower.le, hupper.le⟩
  obtain ⟨t, ht, hFt⟩ := (intermediate_value_Icc hinterval hF.continuousOn) hzero
  exact ⟨t, ht, mem_frontier_of_signedBoundaryDistance_eq_zero problem hFt⟩
noncomputable def boundaryGraphHeight {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z n : Ambient d}
    (hn : IsBoundaryTangentNormal problem z n) :
    (ℝ ∙ n).orthogonal → ℝ := fun p ↦
  if hp : ‖p‖ < problem.ballRadius / 64 then
    Classical.choose (exists_boundary_graph_height problem hn p hp)
  else 0
noncomputable def boundaryGraphCoordinates {d : ℕ}
    (z n : Ambient d) (hn : ‖n‖ = 1) (g : (ℝ ∙ n).orthogonal → ℝ) :
    ((ℝ ∙ n).orthogonal) × ℝ → Ambient d :=
  fun x ↦ z + normalCoordinates n hn (x.1, g x.1 + x.2)
end MathLeanVanishingHorizonBoundaryReg.Internal


