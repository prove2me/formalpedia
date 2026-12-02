-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tripartite_middle_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:53:47.311828+00:00
-- url     : https://prove2.me/submissions/e3c68244-0bd2-45b6-a249-9ff5e7f19a88

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
import Theorems.hex_0a.hex_ca.Thm_QuantumChannel_CPTP_traceOutThird_toFun
import Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map
import Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero
attribute [local simp] QuantumChannel.CPTP.traceOutLeft_toFun
attribute [local simp] QuantumChannel.CPTP.traceOutThird_toFun



set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
open SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (Z : L (A ⊗[ℂ] (B ⊗[ℂ] C))) :
    QuantumChannel.traceOutLeft (traceOutThird Z) =
      QuantumChannel.traceOutRight (ℋ₂ := B) (ℋ₃ := C)
        (QuantumChannel.traceOutLeft Z) := by
  have conjugateEnd_assoc_symm_map (P : L A) (R : L B) (S : L C) :
      conjugateEnd (TensorProduct.assoc ℂ A B C).symm
        (TensorProduct.map P (TensorProduct.map R S)) =
        TensorProduct.map (TensorProduct.map P R) S := by
    apply TensorProduct.ext'
    intro xy z
    induction xy using TensorProduct.induction_on with
    | zero => simp [conjugateEnd]
    | tmul x y => simp [conjugateEnd]
    | add a b ha hb =>
        simp only [add_tmul, map_add] at ha hb ⊢
        rw [ha, hb]
  have traceOutThird_map (P : L A) (Q : L (B ⊗[ℂ] C)) :
      traceOutThird (TensorProduct.map P Q) =
        TensorProduct.map P
          (QuantumChannel.traceOutRight (ℋ₂ := B) (ℋ₃ := C) Q) := by
    obtain ⟨W, rfl⟩ :=
      (endomorphismTensorEquiv (ℋ₁ := B) (ℋ₂ := C)).symm.surjective Q
    induction W using TensorProduct.induction_on with
    | zero =>
        simp only [map_zero, TensorProduct.map_zero_right]
    | tmul R S =>
        rw [endomorphismTensorEquiv_symm_tmul]
        unfold QuantumChannel.traceOutThird
        rw [LinearMap.comp_apply, conjugateEnd_assoc_symm_map,
          traceOutRight_map, traceOutRight_map, TensorProduct.map_smul_right]
    | add W₁ W₂ h₁ h₂ =>
        rw [map_add, TensorProduct.map_add_right, map_add, h₁, h₂, map_add,
          TensorProduct.map_add_right]
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := A) (ℋ₂ := B ⊗[ℂ] C)).symm.surjective Z
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul P Q =>
      rw [endomorphismTensorEquiv_symm_tmul, traceOutThird_map, traceOutLeft_map,
        traceOutLeft_map, map_smul]
  | add W₁ W₂ h₁ h₂ =>
      simp only [map_add]
      rw [h₁, h₂]
end SandwichedRenyiRelativeEntropy
