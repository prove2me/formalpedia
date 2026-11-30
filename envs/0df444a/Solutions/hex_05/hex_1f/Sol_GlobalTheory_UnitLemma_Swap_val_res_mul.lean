-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.val_res_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:19:00.581951+00:00
-- url     : https://prove2.me/submissions/ad0fdad6-73f1-4fa2-a285-b14befc4fa74

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_b4.hex_98.Thm_GlobalTheory_UnitLemma_Swap_val_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (p₁ q₁ p₂ q₂ : K.E[X]) (hp₁ : p₁.Monic) (hq₁ : q₁.Monic) (hp₂ : p₂.Monic) (hq₂ : q₂.Monic)
    (hc : IsCoprime (p₁ * q₁) (p₂ * q₂)) : val K.O (resultant (p₁ * q₁) (p₂ * q₂)) =
      val K.O (resultant p₁ p₂) + val K.O (resultant p₁ q₂) +
        (val K.O (resultant q₁ p₂) + val K.O (resultant q₁ q₂)) := by
  have hd1 : (p₁ * q₁).natDegree = p₁.natDegree + q₁.natDegree := hp₁.natDegree_mul hq₁
  have hd2 : (p₂ * q₂).natDegree = p₂.natDegree + q₂.natDegree := hp₂.natDegree_mul hq₂

  have hR : ∀ f : K.E[X], resultant f (p₂ * q₂) = resultant f p₂ * resultant f q₂ := fun f => by
    have h := resultant_mul_right f p₂ q₂ f.natDegree le_rfl
    rw [← hd2] at h
    exact h

  have hL : resultant (p₁ * q₁) (p₂ * q₂) = resultant p₁ (p₂ * q₂) * resultant q₁ (p₂ * q₂) := by
    have h := resultant_mul_left p₁ q₁ (p₂ * q₂) (p₂ * q₂).natDegree le_rfl
    rw [← hd1] at h
    exact h
  have c11 : IsCoprime p₁ p₂ := (hc.of_mul_left_left).of_mul_right_left
  have c12 : IsCoprime p₁ q₂ := (hc.of_mul_left_left).of_mul_right_right
  have c21 : IsCoprime q₁ p₂ := (hc.of_mul_left_right).of_mul_right_left
  have c22 : IsCoprime q₁ q₂ := (hc.of_mul_left_right).of_mul_right_right
  have n11 := resultant_ne_zero p₁ p₂ c11
  have n12 := resultant_ne_zero p₁ q₂ c12
  have n21 := resultant_ne_zero q₁ p₂ c21
  have n22 := resultant_ne_zero q₁ q₂ c22
  rw [hL, hR, hR, val_mul (mul_ne_zero n11 n12) (mul_ne_zero n21 n22), val_mul n11 n12, val_mul n21 n22]
end GlobalTheory.UnitLemma.Swap
