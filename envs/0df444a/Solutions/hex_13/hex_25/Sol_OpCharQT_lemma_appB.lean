-- Prove2me | solution 1 for OpCharQT.lemma_appB
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:20:33.775827+00:00
-- url     : https://prove2.me/submissions/9daa8db5-c671-49f9-ab57-d4de1555b622

import Mathlib
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT

set_option autoImplicit false

open OpCharQT

theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (P : Set X) (D : Set (X →L[ℝ] ℝ)) (u : X)
    (hP : IsConvexCone P) (hPc : IsClosed P) (hPgen : Submodule.span ℝ P = ⊤)
    (hu : u ∈ intrinsicInterior ℝ P)
    (hD : IsConvexCone D) (hDc : IsClosed D) (hDP : ∀ ρ ∈ D, ∀ e ∈ P, 0 ≤ ρ e) :
    IsCompact {ρ : X →L[ℝ] ℝ | ρ ∈ D ∧ ρ u = 1} := by
  have h0 : (0 : X) ∈ P := hP.1
  -- the affine span of `P` is the whole space
  have hspan : affineSpan ℝ P = ⊤ := by
    have hne : ((affineSpan ℝ P : AffineSubspace ℝ X) : Set X).Nonempty :=
      ⟨0, subset_affineSpan ℝ P h0⟩
    refine (AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp ?_
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0]
    simpa using hPgen
  -- a ball around `u` inside `P`
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball u ε ⊆ P := by
    rw [mem_intrinsicInterior] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    have hnhds := mem_interior_iff_mem_nhds.mp hy
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ε, hε, fun z hz => ?_⟩
    have hzmem : z ∈ affineSpan ℝ P := by
      rw [hspan]
      exact AffineSubspace.mem_top ℝ X z
    have hz' : (⟨z, hzmem⟩ : affineSpan ℝ P) ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      exact hz
    exact hεb hz'
  -- every state has operator norm at most `2/ε`
  have hbound : ∀ ρ ∈ D, ρ u = 1 → ‖ρ‖ ≤ 2 / ε := by
    intro ρ hρD hρu
    have key : ∀ x : X, ‖x‖ < ε → |ρ x| ≤ 1 := by
      intro x hx
      have h1 : u + x ∈ P := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hx)
      have h2 : u - x ∈ P := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hx)
      have e1 := hDP ρ hρD _ h1
      have e2 := hDP ρ hρD _ h2
      rw [map_add, hρu] at e1
      rw [map_sub, hρu] at e2
      rw [abs_le]
      constructor <;> linarith
    refine ContinuousLinearMap.opNorm_le_bound ρ (by positivity) (fun x => ?_)
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have htpos : 0 < ε / (2 * ‖x‖) := by positivity
      have hnorm : ‖(ε / (2 * ‖x‖)) • x‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_eq_div_div_swap, div_self hxpos.ne']
        linarith
      have hk := key ((ε / (2 * ‖x‖)) • x) hnorm
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos htpos, div_mul_eq_mul_div,
        div_le_one (by positivity)] at hk
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
  apply Metric.isCompact_of_isClosed_isBounded
  · show IsClosed (D ∩ {ρ : X →L[ℝ] ℝ | ρ u = 1})
    refine hDc.inter (isClosed_eq ?_ continuous_const)
    exact (ContinuousLinearMap.apply ℝ ℝ u).continuous
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨2 / ε, fun ρ hρ => by
      rw [mem_closedBall_zero_iff]
      exact hbound ρ hρ.1 hρ.2⟩
