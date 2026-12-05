-- Prove2me | solution 1 for Algebra.isDomain_algebraicClosure_tensor_of_isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:11.81974+00:00
-- url     : https://prove2.me/submissions/476148ff-0ff5-475d-bc55-62de669ab999

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.isDomain_algebraicClosure_tensor_of_isFractionRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open TensorProduct

/-- Geometric integrality passes to the fraction field -/
theorem _root_.solution
    {A B L : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    IsDomain (AlgebraicClosure (FractionRing A) ⊗[FractionRing A] L) := by
  classical
  have := hdom
  have : Module.Flat A (AlgebraicClosure (FractionRing A)) :=
    Module.Flat.trans A (FractionRing A) _
  let ι : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  let Ψ : AlgebraicClosure (FractionRing A) ⊗[A] B →ₐ[A] AlgebraicClosure (FractionRing A) ⊗[A] L :=
    Algebra.TensorProduct.map (AlgHom.id A _) ι
  have hΨlin : ∀ z, Ψ z = LinearMap.lTensor (AlgebraicClosure (FractionRing A)) ι.toLinearMap z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => simp [Ψ]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hΨ : Function.Injective Ψ := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap
      (M := AlgebraicClosure (FractionRing A)) ι.toLinearMap (IsFractionRing.injective B L)
    intro x y hxy
    rw [hΨlin, hΨlin] at hxy
    exact h hxy
  let u : B → AlgebraicClosure (FractionRing A) ⊗[A] L := fun s => 1 ⊗ₜ algebraMap B L s
  have hu : ∀ s : B, s ≠ 0 → IsUnit (u s) := fun s hs =>
    (IsUnit.mk0 (algebraMap B L s) ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hs)).map
      (Algebra.TensorProduct.includeRight : L →ₐ[A] _)
  have hΨu : ∀ s : B, Ψ (1 ⊗ₜ s) = u s := fun s => by simp [Ψ, u, ι]
  have hden : ∀ w : AlgebraicClosure (FractionRing A) ⊗[A] L, ∃ s : B, s ≠ 0 ∧
      ∃ z, Ψ z = u s * w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul c ℓ =>
      obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) ℓ
      have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
      refine ⟨s, hs0, c ⊗ₜ b, ?_⟩
      simp only [Ψ, u, ι, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hs0)]
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨s₁, hs₁, z₁, hz₁⟩ := h₁
      obtain ⟨s₂, hs₂, z₂, hz₂⟩ := h₂
      refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, (1 ⊗ₜ s₂) * z₁ + (1 ⊗ₜ s₁) * z₂, ?_⟩
      rw [map_add, map_mul, map_mul, hz₁, hz₂, hΨu, hΨu]
      have hsplit : ∀ x y : L, (1 : AlgebraicClosure (FractionRing A)) ⊗ₜ[A] (x * y) =
          ((1 : AlgebraicClosure (FractionRing A)) ⊗ₜ[A] x) * (1 ⊗ₜ[A] y) := fun x y => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [u, map_mul, hsplit]
      ring
  have hnt : Nontrivial (AlgebraicClosure (FractionRing A) ⊗[A] L) :=
    nontrivial_of_ne (Ψ 1) (Ψ 0) (hΨ.ne one_ne_zero)
  have hnzd : NoZeroDivisors (AlgebraicClosure (FractionRing A) ⊗[A] L) := by
    refine ⟨fun {w w'} hww' => ?_⟩
    obtain ⟨s, hs, z, hz⟩ := hden w
    obtain ⟨s', hs', z', hz'⟩ := hden w'
    have h0 : Ψ (z * z') = Ψ 0 := by
      rw [map_mul, hz, hz', map_zero, mul_mul_mul_comm, hww', mul_zero]
    rcases mul_eq_zero.mp (hΨ h0) with h | h
    · left
      have : u s * w = 0 := by rw [← hz, h, map_zero]
      exact ((hu s hs).mul_right_eq_zero).mp this
    · right
      have : u s' * w' = 0 := by rw [← hz', h, map_zero]
      exact ((hu s' hs').mul_right_eq_zero).mp this
  have hdomAL : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] L) := NoZeroDivisors.to_isDomain _
  exact (IsLocalization.algebraTensorEquiv (nonZeroDivisors A) (FractionRing A)
    (AlgebraicClosure (FractionRing A)) L).injective.isDomain _

end
