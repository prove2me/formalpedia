-- Prove2me | Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
-- name    : Quantum_QuantumMechanics_Channel_Representations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:36:01.503563+00:00
-- url     : https://prove2.me/theorems/4a85d4a8-3a39-5978-8754-e2ea9adc35c0
-- title:
--   Representations
-- statement:
--   Definitions and structural lemmas for Representations, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace QuantumChannel
open QuantumState
open TensorProduct
universe u v w
section RepresentationsOfChannels
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
def ChoiPositive (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) : Prop :=
  0 ≤ choi b Φ
def KrausRep (Φ : T ℋ₁ ℋ₂) (κ : Type*) [DecidableEq κ] [Fintype κ] : Prop :=
  ∃ A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂),
    ∀ X : L ℋ₁, Φ X = ∑ a : κ, (A a).comp (X.comp (LinearMap.adjoint (A a)))
noncomputable def choiRank (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) : ℕ :=
  Module.finrank ℂ (LinearMap.range (choi b Φ))
def HasKraus (Φ : T ℋ₁ ℋ₂) : Prop :=
  ∃ (κ : Type u) (_ : DecidableEq κ) (_ : Fintype κ),
    @KrausRep ℋ₁ ℋ₂ _ _ Φ κ _ _
def HasRankKraus (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) : Prop :=
  ∃ (κ : Type u) (dec : DecidableEq κ) (inst : Fintype κ),
    Fintype.card κ = choiRank b Φ ∧
      @KrausRep ℋ₁ ℋ₂ _ _ Φ κ dec inst
noncomputable def conjugateEnd {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (e : E ≃ₗ[ℂ] F) :
    L E →ₗ[ℂ] L F where
  toFun X := (e : E →ₗ[ℂ] F).comp (X.comp (e.symm : F →ₗ[ℂ] E))
  map_add' X Y := by
    ext x
    simp
  map_smul' c X := by
    ext x
    simp
lemma isPositiveMap_conjugateEnd_comm
    {E : Type u} {F : Type v} [Qudit E] [Qudit F] :
    IsPositiveMap (conjugateEnd (TensorProduct.comm ℂ E F)) := by
  intro X hX
  have hXpos : X.IsPositive := (LinearMap.nonneg_iff_isPositive X).mp hX
  have hcomm :
      LinearMap.adjoint
          (TensorProduct.comm ℂ E F : (E ⊗[ℂ] F) →ₗ[ℂ] (F ⊗[ℂ] E)) =
        ((TensorProduct.comm ℂ E F).symm : (F ⊗[ℂ] E) →ₗ[ℂ] (E ⊗[ℂ] F)) := by
    simpa [TensorProduct.toLinearEquiv_commIsometry] using
      (LinearIsometryEquiv.adjoint_toLinearMap_eq_symm
        (TensorProduct.commIsometry ℂ E F))
  exact (LinearMap.nonneg_iff_isPositive _).mpr <| by
    simpa [conjugateEnd, hcomm] using
      hXpos.conj_adjoint
        (TensorProduct.comm ℂ E F : (E ⊗[ℂ] F) →ₗ[ℂ] (F ⊗[ℂ] E))
@[gcongr]
lemma conjugateEnd_comm_le_conjugateEnd_comm
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    {X Y : L (E ⊗[ℂ] F)} (hXY : X ≤ Y) :
    conjugateEnd (TensorProduct.comm ℂ E F) X ≤
      conjugateEnd (TensorProduct.comm ℂ E F) Y := by
  have hpos : 0 ≤ conjugateEnd (TensorProduct.comm ℂ E F) (Y - X) :=
    isPositiveMap_conjugateEnd_comm (E := E) (F := F) (Y - X) (sub_nonneg.mpr hXY)
  rw [map_sub] at hpos
  exact sub_nonneg.mp hpos
noncomputable def traceOutRight {ℋ₃ : Type u} [Qudit ℋ₃] : T (ℋ₂ ⊗[ℂ] ℋ₃) ℋ₂ :=
  traceOutLeft.comp
    (conjugateEnd (TensorProduct.comm ℂ ℋ₂ ℋ₃))
noncomputable def krausToStinespringOperator
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    ℋ₁ →ₗ[ℂ] (ℋ₂ ⊗[ℂ] EuclideanSpace ℂ κ) where
  toFun x := ∑ a : κ, (A a x) ⊗ₜ[ℂ] (EuclideanSpace.basisFun κ ℂ a)
  map_add' x y := by
    simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [TensorProduct.smul_tmul', Finset.smul_sum]
end RepresentationsOfChannels
end QuantumChannel


