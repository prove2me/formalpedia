-- Prove2me | Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
-- name    : Quantum_QuantumMechanics_Channel_ChoiKraus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:39:21.53386+00:00
-- url     : https://prove2.me/theorems/13624a7a-db0e-5576-8765-a4d75085e237
-- title:
--   Choi Kraus
-- statement:
--   Definitions and structural lemmas for Choi Kraus, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Theorems.hex_38.hex_f0.Thm_QuantumChannel_linearMap_eq_sum_outer_product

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
lemma endomorphismTensorEquiv_symm_outer_product
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (u v : E) (x y : F) :
    (endomorphismTensorEquiv (ℋ₁ := E) (ℋ₂ := F)).symm
      ((outer_product u v) ⊗ₜ[ℂ] (outer_product x y)) =
        outer_product (u ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y) := by
  apply LinearMap.ext
  intro z
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro a b
    simp [endomorphismTensorEquiv, outer_product, TensorProduct.inner_tmul, smul_tmul']
  · intro z₁ z₂ hz₁ hz₂
    simp [hz₁, hz₂]
@[deprecated endomorphismTensorEquiv_symm_outer_product (since := "2026-09-26")]
alias l_tensor_equiv_symm_outer_product := endomorphismTensorEquiv_symm_outer_product
lemma endomorphismTensorEquiv_outer_product_tmul
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (u v : E) (x y : F) :
    (endomorphismTensorEquiv (ℋ₁ := E) (ℋ₂ := F))
      (outer_product (u ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y)) =
        (outer_product u v) ⊗ₜ[ℂ] (outer_product x y) := by
  apply (endomorphismTensorEquiv (ℋ₁ := E) (ℋ₂ := F)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (endomorphismTensorEquiv_symm_outer_product (E := E) (F := F) u v x y).symm
@[deprecated endomorphismTensorEquiv_outer_product_tmul (since := "2026-09-26")]
alias l_tensor_equiv_outer_product_tmul := endomorphismTensorEquiv_outer_product_tmul
set_option linter.flexible false in
lemma endomorphismTensorEquiv_symm_outer_product_apply
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (u v x : E) (T : L F) (y : F) :
    ((endomorphismTensorEquiv (ℋ₁ := E) (ℋ₂ := F)).symm
      ((outer_product u v) ⊗ₜ[ℂ] T)) (x ⊗ₜ[ℂ] y) =
        (outer_product u v x) ⊗ₜ[ℂ] T y := by
  let b := stdOrthonormalBasis ℂ F
  rw [linearMap_eq_sum_outer_product b T]
  rw [TensorProduct.tmul_sum]
  rw [map_sum]
  simp only [LinearMap.sum_apply, endomorphismTensorEquiv_symm_outer_product]
  simp [outer_product_eq_rankOne, TensorProduct.inner_tmul]
  rw [TensorProduct.tmul_sum]
  simp [smul_tmul', smul_smul, mul_comm]
@[deprecated endomorphismTensorEquiv_symm_outer_product_apply (since := "2026-09-26")]
alias l_tensor_equiv_symm_outer_product_apply := endomorphismTensorEquiv_symm_outer_product_apply
noncomputable def tensorRightSlice
    {κ : Type*} [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) (i : κ) :
    E ⊗[ℂ] F →ₗ[ℂ] E :=
  (TensorProduct.rid ℂ E : (E ⊗[ℂ] ℂ) →ₗ[ℂ] E) ∘ₗ
    TensorProduct.map LinearMap.id (b.toBasis.coord i)
end RepresentationsOfChannels
end QuantumChannel


