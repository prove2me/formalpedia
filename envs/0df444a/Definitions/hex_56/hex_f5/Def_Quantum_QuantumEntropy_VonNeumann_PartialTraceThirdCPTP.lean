-- Prove2me | Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
-- name    : Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:56:09.959219+00:00
-- url     : https://prove2.me/theorems/56f539e5-7e2a-5651-8da4-0f3c45c4ff1d
-- title:
--   Partial Trace Third CPTP
-- statement:
--   Definitions and structural lemmas for Partial Trace Third CPTP, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/PartialTraceThirdCPTP.lean

import Definitions.hex_98.hex_ad.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceCPTP
import Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
import Theorems.hex_79.hex_66.Thm_QuantumChannel_cp_of_krausRep
import Theorems.hex_0e.hex_8c.Thm_QuantumChannel_cp_traceOutRight
import Theorems.hex_e7.hex_fa.Thm_QuantumChannel_isCompletelyPositive_comp
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
attribute [local simp] QuantumChannel.CPTP.traceOutLeft_toFun


set_option autoImplicit true
namespace QuantumChannel
open QuantumState TensorProduct
universe u
section TraceConj
variable {E : Type*} {F : Type*} [Qudit E] [Qudit F]
lemma trace_conjugateEnd (e : E ≃ₗ[ℂ] F) (X : L E) :
    Tr (conjugateEnd e X) = Tr X := by
  change Tr ((e : E →ₗ[ℂ] F) ∘ₗ (X ∘ₗ (e.symm : F →ₗ[ℂ] E))) = Tr X
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hid : ((e.symm : F →ₗ[ℂ] E) ∘ₗ (e : E →ₗ[ℂ] F)) = LinearMap.id := by
    ext x; simp
  rw [hid, LinearMap.comp_id]
end TraceConj
section TraceOutRightTP
variable {ℋ₁ : Type*} {ℋ₂ : Type*} [Qudit ℋ₁] [Qudit ℋ₂]
lemma trace_traceOutRight (Z : L (ℋ₁ ⊗[ℂ] ℋ₂)) :
    Tr (traceOutRight (ℋ₂ := ℋ₁) (ℋ₃ := ℋ₂) Z) = Tr Z := by
  unfold traceOutRight
  rw [LinearMap.comp_apply, trace_traceOutLeft, trace_conjugateEnd]
end TraceOutRightTP
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
lemma adjoint_assoc_symm_toLinearMap :
    LinearMap.adjoint
        (((TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm :
          (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) ≃ₗ[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃)) :
          (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) →ₗ[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃)) =
      ((TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃ :
          ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃) ≃ₗ[ℂ] (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
          ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃) →ₗ[ℂ] (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) := by
  simpa using
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm
      (TensorProduct.assocIsometry ℂ ℋ₁ ℋ₂ ℋ₃).symm
theorem krausRep_conjugateEnd_assoc_symm :
    KrausRep (ℋ₁ := ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) (ℋ₂ := (ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃)
      (conjugateEnd (TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm) (Fin 1) := by
  refine ⟨fun _ =>
    (((TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm :
      (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) ≃ₗ[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃)) :
      (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) →ₗ[ℂ] ((ℋ₁ ⊗[ℂ] ℋ₂) ⊗[ℂ] ℋ₃)), fun X => ?_⟩
  rw [Fin.sum_univ_one, adjoint_assoc_symm_toLinearMap]
  rfl
noncomputable def traceOutThird : T (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) (ℋ₁ ⊗[ℂ] ℋ₂) :=
  (traceOutRight (ℋ₂ := ℋ₁ ⊗[ℂ] ℋ₂) (ℋ₃ := ℋ₃)) ∘ₗ
    conjugateEnd (TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm
lemma trace_traceOutThird (X : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    Tr (traceOutThird X) = Tr X := by
  unfold traceOutThird
  rw [LinearMap.comp_apply, trace_traceOutRight, trace_conjugateEnd]
theorem cp_traceOutThird :
    IsCompletelyPositive
      (traceOutThird : T (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) (ℋ₁ ⊗[ℂ] ℋ₂)) := by
  exact isCompletelyPositive_comp
    (conjugateEnd (TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm)
    (traceOutRight (ℋ₂ := ℋ₁ ⊗[ℂ] ℋ₂) (ℋ₃ := ℋ₃))
    (cp_of_krausRep _ krausRep_conjugateEnd_assoc_symm)
    (cp_traceOutRight (stdOrthonormalBasis ℂ ℋ₃))
noncomputable def CPTP.traceOutThird (ℋ₁ ℋ₂ ℋ₃ : Type u)
    [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃] :
    CPTP (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) (ℋ₁ ⊗[ℂ] ℋ₂) := by
  let Ψ : CompletelyPositiveMap
      (L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) (L (ℋ₁ ⊗[ℂ] ℋ₂)) :=
    { (QuantumChannel.traceOutThird :
        T (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) (ℋ₁ ⊗[ℂ] ℋ₂)) with
      map_cstarMatrix_nonneg' := by
        intro k M hM
        exact (isCompletelyPositive_iff_cstarMatrix_nonneg
          (QuantumChannel.traceOutThird :
            T (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃)) (ℋ₁ ⊗[ℂ] ℋ₂))).mp
          (cp_traceOutThird (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₃)) k M hM }
  exact
    { Ψ with
      trace_map := by
        intro ρ
        exact (trace_traceOutThird ρ).symm }
end QuantumChannel


