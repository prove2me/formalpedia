-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pdSetLM_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:31.453145+00:00
-- url     : https://prove2.me/submissions/f28ae731-ac08-40aa-ac7e-5fa675621b5f

import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate


set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ℋ₁ ℋ₂ : Type u₅} [Qudit ℋ₁] [Qudit ℋ₂]
    [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    {A : L ℋ₁} {B : L ℋ₂} (hA : A ∈ pdSetLM (ℋ := ℋ₁)) (hB : B ∈ pdSetLM (ℋ
      := ℋ₂)) :
    (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) ∈ pdSetLM (ℋ := ℋ₁ ⊗[ℂ]
      ℋ₂) := by
  have hA_strict := (pdSetLM_strictPositivity_certificate A).1 hA
  have hB_strict := (pdSetLM_strictPositivity_certificate B).1 hB
  let r : L ℋ₁ →⋆ₐ[ℂ] L (ℋ₁ ⊗[ℂ] ℋ₂) :=
    TensorCFC.rTensorStarAlgHom (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)
  let l : L ℋ₂ →⋆ₐ[ℂ] L (ℋ₁ ⊗[ℂ] ℋ₂) :=
    TensorCFC.lTensorStarAlgHom (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)
  have hT_rl : (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) = r A * l B := by
    exact TensorCFC.map_eq_rTensor_mul_lTensor A B
  have hT_lr : (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) = l B * r A := by
    exact TensorCFC.map_eq_lTensor_mul_rTensor A B
  have hcomm : Commute (r A) (l B) := by
    change r A * l B = l B * r A
    rw [← hT_rl, ← hT_lr]
  have hT_nn : (0 : L (ℋ₁ ⊗[ℂ] ℋ₂)) ≤ TensorProduct.map A B := by
    letI : ContinuousFunctionalCalculus ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) IsSelfAdjoint :=
      (fun (H : Type u₅) [Qudit H] =>
        (inferInstance : ContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
    letI : NonUnitalContinuousFunctionalCalculus ℝ (ℋ₁ ⊗[ℂ] ℋ₂ →ₗ[ℂ] ℋ₁ ⊗[ℂ] ℋ₂) IsSelfAdjoint :=
      (fun (H : Type u₅) [Qudit H] =>
        (inferInstance : NonUnitalContinuousFunctionalCalculus ℝ (L H) IsSelfAdjoint)) (ℋ₁ ⊗[ℂ] ℋ₂)
    letI : NonnegSpectrumClass ℝ (L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
      (fun (H : Type u₅) [Qudit H] =>
        (inferInstance : NonnegSpectrumClass ℝ (L H))) (ℋ₁ ⊗[ℂ] ℋ₂)
    rw [hT_rl]
    exact Commute.mul_nonneg (map_nonneg r hA_strict.nonneg)
      (map_nonneg l hB_strict.nonneg) hcomm
  have hT_unit : IsUnit (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) := by
    rw [hT_rl]
    exact (IsUnit.map r hA_strict.isUnit).mul (IsUnit.map l hB_strict.isUnit)
  apply (pdSetLM_strictPositivity_certificate _).2
  exact hT_unit.isStrictlyPositive hT_nn
end SandwichedRenyiRelativeEntropy
