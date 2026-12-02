-- Prove2me | solution 1 for QuantumChannel.outer_product_vec_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:46:48.562171+00:00
-- url     : https://prove2.me/submissions/6ac3abc3-94b1-4a70-a91c-6857edb2f55c

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_cd.hex_3d.Thm_QuantumChannel_outer_product_sum
import Theorems.hex_6c.hex_c9.Thm_QuantumChannel_vec_apply


set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (b : Module.Basis ι ℂ ℋ₁) (A : ℋ₁ →ₗ[ℂ] ℋ₂) :
    outer_product (vec b A) (vec b A) =
      ∑ i : ι, ∑ j : ι,
        (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₁)).symm
          ((outer_product (A (b i)) (A (b j))) ⊗ₜ[ℂ] outer_product (b i) (b j)) := by
  rw [vec_apply]
  rw [show outer_product (∑ i : ι, A (b i) ⊗ₜ[ℂ] b i)
      (∑ i : ι, A (b i) ⊗ₜ[ℂ] b i) =
      ∑ i : ι, ∑ j : ι,
        outer_product (A (b i) ⊗ₜ[ℂ] b i) (A (b j) ⊗ₜ[ℂ] b j) by
    exact outer_product_sum
      (fun i : ι => A (b i) ⊗ₜ[ℂ] b i)
      (fun i : ι => A (b i) ⊗ₜ[ℂ] b i)]
  simp_rw [← endomorphismTensorEquiv_symm_outer_product]
end QuantumChannel
