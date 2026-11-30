-- Prove2me | solution 1 for exists_tail_subspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:16.789315+00:00
-- url     : https://prove2.me/submissions/e4ffeed7-0ba9-4d47-8712-e5a67845ad54

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_50.hex_01.Thm_exists_orthonormal_tail_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {A : E →L[ℂ] E} (hA : IsPosTraceClass A) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧
      ∀ y ∈ Wᗮ, RCLike.re ⟪y, A y⟫_ℂ ≤ ε * ‖y‖ ^ 2 := by
  obtain ⟨N, v, -, hv⟩ := exists_orthonormal_tail_le hA hε
  refine ⟨Submodule.span ℂ (Set.range v), FiniteDimensional.span_of_finite ℂ (Set.finite_range v),
    fun y hy => hv y fun i => ?_⟩
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self i)) hy
