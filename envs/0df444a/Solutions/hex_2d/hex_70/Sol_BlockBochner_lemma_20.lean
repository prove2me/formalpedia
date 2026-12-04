-- Prove2me | solution 1 for BlockBochner.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:44:20.730046+00:00
-- url     : https://prove2.me/submissions/90a90243-c2dd-4994-9ea3-7c59ddd5afce

import Mathlib

open ContinuousLinearMap

theorem solution {H₀ H₁ H₂ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (d₀ : H₀ →L[ℝ] H₁) (d₁ : H₁ →L[ℝ] H₂) (hd : d₁ ∘L d₀ = 0) {α : ℝ} (hα : 0 < α)
    (hB : ∀ x, α * ‖x‖ ^ 2 ≤
      inner ℝ x ((d₀ ∘L ContinuousLinearMap.adjoint d₀ + ContinuousLinearMap.adjoint d₁ ∘L d₁) x)) :
    let Q := ContinuousLinearMap.adjoint d₀ ∘L d₀
    let B := d₀ ∘L ContinuousLinearMap.adjoint d₀ + ContinuousLinearMap.adjoint d₁ ∘L d₁
    IsUnit B ∧ Q ∘L Q = ContinuousLinearMap.adjoint d₀ ∘L B ∘L d₀ ∧
      (∀ x, α * inner ℝ x (Q x) ≤ inner ℝ x ((Q ∘L Q) x)) ∧
      (LinearMap.ker d₀.toLinearMap)ᗮ.starProjection =
        ContinuousLinearMap.adjoint d₀ ∘L Ring.inverse B ∘L d₀ ∧
      ∀ x, inner ℝ x ((LinearMap.ker d₀.toLinearMap)ᗮ.starProjection x) ≤
        α⁻¹ * inner ℝ x (Q x) := by
  intro Q B
  have hBx : ∀ x, α * ‖x‖ ^ 2 ≤ inner ℝ x (B x) := hB
  have hd' : ∀ x, d₁ (d₀ x) = 0 := fun x => by
    simpa using congrArg (fun f => f x) hd
  -- invertibility via Lax–Milgram
  have hcoer : IsCoercive ((innerSL ℝ : H₁ →L[ℝ] H₁ →L[ℝ] ℝ) ∘L B) := by
    refine ⟨α, hα, fun u => ?_⟩
    have := hBx u
    show α * ‖u‖ * ‖u‖ ≤ inner ℝ (B u) u
    rw [real_inner_comm]
    nlinarith [this]
  have hBe : (hcoer.continuousLinearEquivOfBilin : H₁ →L[ℝ] H₁) = B := by
    ext v
    refine ext_inner_right ℝ (fun w => ?_)
    rw [ContinuousLinearEquiv.coe_coe, hcoer.continuousLinearEquivOfBilin_apply]
    rfl
  have hU : IsUnit B := by
    rw [← hBe]
    exact ⟨⟨_, _, hcoer.continuousLinearEquivOfBilin.coe_comp_coe_symm,
      hcoer.continuousLinearEquivOfBilin.coe_symm_comp_coe⟩, rfl⟩
  have hBinv : ∀ y, B (Ring.inverse B y) = y := fun y => by
    have := Ring.mul_inverse_cancel B hU
    simpa using congrArg (fun f : H₁ →L[ℝ] H₁ => f y) this
  have hQQ : Q ∘L Q = adjoint d₀ ∘L B ∘L d₀ := by
    ext x
    simp [Q, B, hd']
  have hQx : ∀ x, inner ℝ x (Q x) = ‖d₀ x‖ ^ 2 := fun x => by
    simp [Q, adjoint_inner_right]
  have hP : (LinearMap.ker d₀.toLinearMap)ᗮ.starProjection =
      adjoint d₀ ∘L Ring.inverse B ∘L d₀ := by
    ext x
    set y := Ring.inverse B (d₀ x) with hy
    have hBy : B y = d₀ x := hBinv _
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' : d₀ u = 0 := hu
      simp [adjoint_inner_right, hu']
    · -- x - d₀* y ∈ ker d₀ = (ker d₀)ᗮᗮ
      apply Submodule.le_orthogonal_orthogonal
      show d₀ (x - adjoint d₀ y) = 0
      -- d₁ d₁* d₁ y = 0
      have h1 : d₁ (B y) = 0 := by rw [hBy, hd']
      have h2 : d₁ (adjoint d₁ (d₁ y)) = 0 := by
        have : d₁ (B y) = d₁ (d₀ (adjoint d₀ y)) + d₁ (adjoint d₁ (d₁ y)) := by
          simp [B]
        rw [this, hd', zero_add] at h1
        exact h1
      have h3 : adjoint d₁ (d₁ y) = 0 := by
        have : inner ℝ (adjoint d₁ (d₁ y)) (adjoint d₁ (d₁ y)) = 0 := by
          rw [adjoint_inner_left, h2, inner_zero_right]
        exact inner_self_eq_zero.mp this
      have h4 : d₀ (adjoint d₀ y) = d₀ x := by
        have : B y = d₀ (adjoint d₀ y) + adjoint d₁ (d₁ y) := by simp [B]
        rw [← hBy, this, h3, add_zero]
      rw [map_sub, h4, sub_self]
  refine ⟨hU, hQQ, ?_, ?_, ?_⟩
  · intro x
    rw [hQQ, hQx]
    have : inner ℝ x ((adjoint d₀ ∘L B ∘L d₀) x) = inner ℝ (d₀ x) (B (d₀ x)) := by
      simp [adjoint_inner_right]
    rw [this]
    exact hBx _
  · exact hP
  · intro x
    rw [hP, hQx]
    set y := Ring.inverse B (d₀ x)
    have hBy : B y = d₀ x := hBinv _
    have e1 : inner ℝ x ((adjoint d₀ ∘L Ring.inverse B ∘L d₀) x) = inner ℝ (d₀ x) y := by
      simp [y, adjoint_inner_right]
    rw [e1]
    have h1 : α * ‖y‖ ^ 2 ≤ inner ℝ (d₀ x) y := by
      rw [← hBy, real_inner_comm]; exact hBx y
    have h2 : inner ℝ (d₀ x) y ≤ ‖d₀ x‖ * ‖y‖ := real_inner_le_norm _ _
    rw [le_inv_mul_iff₀ hα]
    nlinarith [sq_nonneg (‖d₀ x‖ - α * ‖y‖)]
