-- Prove2me | solution 1 for GlobalTheory.T.tensor_fraction_injective_of_tensor_injective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:27:13.252487+00:00
-- url     : https://prove2.me/submissions/13c1bcf1-4f6b-4d4c-a194-03300d39200d

import Mathlib
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFractionInjectiveOfTensorInjective
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_84.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFractionInjectiveOfTensorInjectiveStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (R R₁ B K L : Type) [CommRing R] [CommRing R₁] [CommRing B] [Field K] [Field L] [Algebra R R₁] [Algebra R B] [Algebra R K] [Algebra B K] [IsScalarTower R B K] [IsFractionRing B K] (θ : K →+* L) (c : R₁ →+* L) (β : B ⊗[R] R₁ →+ L), Function.Injective β → (∀ b r, β (b ⊗ₜ[R] r) = θ (algebraMap B K b) * c r) → ∀ (n : ℕ) (u : Fin n → K) (r : Fin n → R₁), ∑ j, c (r j) * θ (u j) = 0 → ∑ j, u j ⊗ₜ[R] r j = 0 := by
  intro R R₁ B K L _ _ _ _ _ _ _ _ _ _ _ θ c β hβ hβt n u r hsum
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) (Finset.univ : Finset (Fin n)) u
  have hd' : ∀ i, ∃ y : B, algebraMap B K y = (d : B) • u i := fun i => hd i (Finset.mem_univ i)
  choose a ha using hd'
  have hdK : algebraMap B K d ≠ 0 := (IsLocalization.map_units K d).ne_zero
  have hB : (∑ j, a j ⊗ₜ[R] r j : B ⊗[R] R₁) = 0 := by
    apply hβ
    rw [map_zero, map_sum]
    simp_rw [hβt, ha]
    calc ∑ j, θ ((d:B) • u j) * c (r j) = θ (algebraMap B K d) * ∑ j, c (r j) * θ (u j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, map_mul]; ring
      _ = 0 := by rw [hsum, mul_zero]
  let φ : B →ₗ[R] K := (IsScalarTower.toAlgHom R B K).toLinearMap
  have hK : (∑ j, ((algebraMap B K d) * u j) ⊗ₜ[R] r j : K ⊗[R] R₁) = 0 := by
    have h := congrArg (LinearMap.rTensor R₁ φ) hB
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.rTensor_tmul]
    congr 1
    show _ = algebraMap B K (a j)
    rw [ha, Algebra.smul_def]
  have h2 : (algebraMap B K d) • (∑ j, u j ⊗ₜ[R] r j) = 0 := by
    rw [Finset.smul_sum]
    rw [← hK]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  have h4 : (algebraMap B K d)⁻¹ • (algebraMap B K d) • (∑ j, u j ⊗ₜ[R] r j) = ∑ j, u j ⊗ₜ[R] r j :=
    inv_smul_smul₀ hdK _
  rw [h2, smul_zero] at h4
  exact h4.symm
