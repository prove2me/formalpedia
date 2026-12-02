-- Prove2me | Definitions.hex_98.hex_ad.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP
-- name    : Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:52:40.653622+00:00
-- url     : https://prove2.me/theorems/98adeb42-5ae8-56ea-9057-894d779351d2
-- title:
--   Partial Trace CPTP
-- statement:
--   Definitions and structural lemmas for Partial Trace CPTP, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/PartialTraceCPTP.lean

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_79.hex_66.Thm_QuantumChannel_cp_of_krausRep
import Theorems.hex_0e.hex_8c.Thm_QuantumChannel_cp_traceOutRight
import Theorems.hex_e7.hex_fa.Thm_QuantumChannel_isCompletelyPositive_comp
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg

set_option autoImplicit true
namespace QuantumChannel
open QuantumState TensorProduct
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
lemma adjoint_comm_toLinearMap :
    LinearMap.adjoint
        ((TensorProduct.comm ℂ ℋ₁ ℋ₂ : (ℋ₁ ⊗[ℂ] ℋ₂) ≃ₗ[ℂ] (ℋ₂ ⊗[ℂ] ℋ₁)) :
          (ℋ₁ ⊗[ℂ] ℋ₂) →ₗ[ℂ] (ℋ₂ ⊗[ℂ] ℋ₁)) =
      ((TensorProduct.comm ℂ ℋ₁ ℋ₂).symm : (ℋ₂ ⊗[ℂ] ℋ₁) →ₗ[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) := by
  simpa [TensorProduct.toLinearEquiv_commIsometry] using
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm (TensorProduct.commIsometry ℂ ℋ₁ ℋ₂)
theorem krausRep_conjugateEnd_comm :
    KrausRep (ℋ₁ := ℋ₁ ⊗[ℂ] ℋ₂) (ℋ₂ := ℋ₂ ⊗[ℂ] ℋ₁)
      (conjugateEnd (TensorProduct.comm ℂ ℋ₁ ℋ₂)) (Fin 1) := by
  refine ⟨fun _ =>
    ((TensorProduct.comm ℂ ℋ₁ ℋ₂ : (ℋ₁ ⊗[ℂ] ℋ₂) ≃ₗ[ℂ] (ℋ₂ ⊗[ℂ] ℋ₁)) :
      (ℋ₁ ⊗[ℂ] ℋ₂) →ₗ[ℂ] (ℋ₂ ⊗[ℂ] ℋ₁)), fun X => ?_⟩
  rw [Fin.sum_univ_one, adjoint_comm_toLinearMap]
  rfl
lemma conjugateEnd_comm_conjugateEnd_comm (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    conjugateEnd (TensorProduct.comm ℂ ℋ₂ ℋ₁)
      (conjugateEnd (TensorProduct.comm ℂ ℋ₁ ℋ₂) X) = X := by
  have hswap : (TensorProduct.comm ℂ ℋ₂ ℋ₁ : (ℋ₂ ⊗[ℂ] ℋ₁) ≃ₗ[ℂ] (ℋ₁ ⊗[ℂ] ℋ₂)) =
      (TensorProduct.comm ℂ ℋ₁ ℋ₂).symm := rfl
  apply LinearMap.ext
  intro z
  simp only [conjugateEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hswap, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
lemma traceOutLeft_eq_traceOutRight_comp :
    (traceOutLeft : T (ℋ₁ ⊗[ℂ] ℋ₂) ℋ₂) =
      (traceOutRight (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₁)).comp
        (conjugateEnd (TensorProduct.comm ℂ ℋ₁ ℋ₂)) := by
  apply LinearMap.ext
  intro X
  change traceOutLeft X =
    traceOutRight (conjugateEnd (TensorProduct.comm ℂ ℋ₁ ℋ₂) X)
  unfold traceOutRight
  rw [LinearMap.comp_apply, conjugateEnd_comm_conjugateEnd_comm]
theorem cp_traceOutLeft :
    IsCompletelyPositive (traceOutLeft : T (ℋ₁ ⊗[ℂ] ℋ₂) ℋ₂) := by
  rw [traceOutLeft_eq_traceOutRight_comp]
  exact isCompletelyPositive_comp
    (conjugateEnd (TensorProduct.comm ℂ ℋ₁ ℋ₂))
    (traceOutRight (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₁))
    (cp_of_krausRep _ krausRep_conjugateEnd_comm)
    (cp_traceOutRight (stdOrthonormalBasis ℂ ℋ₁))
lemma trace_traceOutLeft (X : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    Tr (traceOutLeft X) = Tr X := by
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)).symm.surjective X
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul P Q =>
      rw [traceOutLeft_tmul, endomorphismTensorEquiv_symm_tmul, map_smul, smul_eq_mul,
        LinearMap.trace_tensorProduct']
  | add W₁ W₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add, h₁, h₂]
noncomputable def CPTP.traceOutLeft (ℋ₁ : Type u) (ℋ₂ : Type v)
    [Qudit ℋ₁] [Qudit ℋ₂] :
    CPTP (ℋ₁ ⊗[ℂ] ℋ₂) ℋ₂ := by
  let Ψ : CompletelyPositiveMap (L (ℋ₁ ⊗[ℂ] ℋ₂)) (L ℋ₂) :=
    { (QuantumChannel.traceOutLeft : T (ℋ₁ ⊗[ℂ] ℋ₂) ℋ₂) with
      map_cstarMatrix_nonneg' := by
        intro k M hM
        exact (isCompletelyPositive_iff_cstarMatrix_nonneg
          (QuantumChannel.traceOutLeft : T (ℋ₁ ⊗[ℂ] ℋ₂) ℋ₂)).mp
          (cp_traceOutLeft (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂)) k M hM }
  exact
    { Ψ with
      trace_map := by
        intro ρ
        exact (trace_traceOutLeft ρ).symm }
end QuantumChannel


