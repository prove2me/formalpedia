-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ProdId.identity_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:41.696936+00:00
-- url     : https://prove2.me/submissions/4d3c5c20-33cd-4b7a-9a31-cd7e409b54be

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
import Theorems.hex_54.hex_45.Thm_GlobalTheory_UnitLemma_ProdId_val_mul
import Theorems.hex_11.hex_2c.Thm_GlobalTheory_UnitLemma_ProdId_isUnit_of_val
import Theorems.hex_fe.hex_dc.Thm_GlobalTheory_UnitLemma_ProdId_resultant_map
import Theorems.hex_d6.hex_08.Thm_GlobalTheory_UnitLemma_ProdId_idem_mem
import Theorems.hex_6b.hex_af.Thm_GlobalTheory_UnitLemma_ProdId_stSum_prod
import Theorems.hex_5a.hex_c1.Thm_GlobalTheory_UnitLemma_ProdId_kapSum_prod
import Theorems.hex_46.hex_77.Thm_GlobalTheory_UnitLemma_ProdId_resultant_four
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_d3.Thm_GlobalTheory_UnitLemma_LieEnd_prod_P
import Theorems.hex_ec.hex_04.Thm_GlobalTheory_UnitLemma_LieEnd_q_ne_zero
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_UnitLemma_Orbit_prod_P
import Theorems.hex_81.hex_50.Thm_GlobalTheory_UnitLemma_Orbit_val_unit
import Theorems.hex_70.hex_45.Thm_P2M_GlobalTheory_UnitLemma_Orbit_exists_monic_map_eq_charpoly__518c0881fa8f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}
namespace GlobalTheory.UnitLemma.ProdId
theorem _root_.solution : ∀ (K : UQ) (B₁ B₂ C₁ C₂ : InvAlg K), ((B₁.P * B₂.P) * (C₁.P * C₂.P)).Separable →
    IsIntegral K.O B₁.g → IsIntegral K.O B₂.g → IsIntegral K.O C₁.g → IsIntegral K.O C₂.g →
    val K.O (resultant (B₁.P * B₂.P) (C₁.P * C₂.P)) = 0 → InvAlg.Identity B₁ B₂ → InvAlg.Identity C₁ C₂ →
    InvAlg.Identity (B₁.prod C₁) (B₂.prod C₂) := by
  intro K B₁ B₂ C₁ C₂ hs i₁ i₂ j₁ j₂ hv hB hC
  have sB := hs.of_mul_left
  have sC := hs.of_mul_right
  obtain ⟨p₁, m₁, e₁⟩ := exists_monic_map_eq_charpoly₂ B₁ sB.of_mul_left i₁
  obtain ⟨p₂, m₂, e₂⟩ := exists_monic_map_eq_charpoly₂ B₂ sB.of_mul_right i₂
  obtain ⟨r₁, n₁, f₁⟩ := exists_monic_map_eq_charpoly₂ C₁ sC.of_mul_left j₁
  obtain ⟨r₂, n₂, f₂⟩ := exists_monic_map_eq_charpoly₂ C₂ sC.of_mul_right j₂
  have eB : (p₁ * p₂).map (algebraMap K.O K.E) = B₁.P * B₂.P := by rw [Polynomial.map_mul, e₁, e₂]
  have eC : (r₁ * r₂).map (algebraMap K.O K.E) = C₁.P * C₂.P := by rw [Polynomial.map_mul, f₁, f₂]
  have hcop : IsCoprime (p₁ * p₂) (r₁ * r₂) := by
    have h0 := resultant_ne_zero _ _ hs.isCoprime
    rw [← eB, ← eC, resultant_map] at h0 hv
    exact (isUnit_resultant_iff_isCoprime (m₁.mul m₂)).1 (isUnit_of_val _ h0 hv)
  have s₁ : (B₁.P * C₁.P).Separable :=
    hs.of_dvd (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))
  have s₂ : (B₂.P * C₂.P).Separable :=
    hs.of_dvd (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _))
  have hk := kapSum_prod B₁ B₂ C₁ C₂ (by rw [prod_P, prod_P]; exact hs)
    (idem_mem _ _ _ _ (eB.trans (prod_P _ _).symm) (eC.trans (prod_P _ _).symm) hcop)
  have h₁ := stSum_prod B₁ C₁ s₁ (idem_mem _ _ _ _ e₁ f₁ hcop.of_mul_left_left.of_mul_right_left)
  have h₂ := stSum_prod B₂ C₂ s₂ (idem_mem _ _ _ _ e₂ f₂ hcop.of_mul_left_right.of_mul_right_right)
  have hr : val K.O (resultant (B₁.P * C₁.P) (B₂.P * C₂.P)) =
      val K.O (resultant B₁.P B₂.P) + val K.O (resultant C₁.P C₂.P) := by
    have u₁ : IsUnit (resultant p₁ r₂) :=
      (isUnit_resultant_iff_isCoprime m₁).2 hcop.of_mul_left_left.of_mul_right_right
    have u₂ : IsUnit (resultant r₁ p₂) :=
      (isUnit_resultant_iff_isCoprime n₁).2 hcop.of_mul_left_right.of_mul_right_left.symm
    have a₁ := resultant_ne_zero _ _ sB.isCoprime
    have a₂ := resultant_ne_zero _ _ sC.isCoprime
    have hu : resultant B₁.P C₂.P * resultant C₁.P B₂.P =
        algebraMap K.O K.E (resultant p₁ r₂ * resultant r₁ p₂) := by
      rw [map_mul, ← resultant_map, ← resultant_map, e₁, e₂, f₁, f₂]
    rw [resultant_four (p₁ := B₁.P) (p₂ := B₂.P) (r₁ := C₁.P) (r₂ := C₂.P) (LinearMap.charpoly_monic _)
      (LinearMap.charpoly_monic _) (LinearMap.charpoly_monic _) (LinearMap.charpoly_monic _), hu,
      val_mul (mul_ne_zero a₁ a₂) ((u₁.mul u₂).map _).ne_zero, val_mul a₁ a₂, val_unit _ (u₁.mul u₂), add_zero]
  have hq : (-(K.q : ℚ)) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (LieEnd.q_ne_zero K))
  unfold InvAlg.Identity at hB hC ⊢
  rw [prod_P, prod_P, hr, hk, h₁, h₂, neg_add, zpow_add₀ hq, mul_mul_mul_comm, hB, hC]
  ring
end GlobalTheory.UnitLemma.ProdId
