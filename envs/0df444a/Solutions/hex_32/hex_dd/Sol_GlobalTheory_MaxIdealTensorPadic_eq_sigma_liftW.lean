-- Prove2me | solution 1 for GlobalTheory.MaxIdealTensorPadic.eq_sigma_liftW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:59:16.04173+00:00
-- url     : https://prove2.me/submissions/675afebb-66cb-4853-a89f-4c7c24ad62a9

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_93.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOverStatement
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxIdealTensorPadic
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
namespace GlobalTheory.MaxIdealTensorPadic
theorem _root_.solution (f : ℚ_[p] ⊗[ℚ] G.F →+* PadicAlgCl p)
    (hf : ∀ a : ℚ_[p], f (a ⊗ₜ 1) = algebraMap ℚ_[p] (PadicAlgCl p) a)
    (i : Fin G.m) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (h : ∀ x : G.F, f (1 ⊗ₜ x) = σ (G.emb i x)) (y : ℚ_[p] ⊗[ℚ] G.F) :
    f y = σ ((G.liftW i y : G.Fw i) : PadicAlgCl p) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    have e : (a ⊗ₜ[ℚ] x : ℚ_[p] ⊗[ℚ] G.F) = (a ⊗ₜ 1) * (1 ⊗ₜ x) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e, map_mul, hf, h, map_mul, MulMemClass.coe_mul, map_mul]
    congr 1
    · simp [HTGroup.liftW, Algebra.TensorProduct.lift_tmul, HTGroup.embW]
    · congr 1
      simp only [HTGroup.liftW, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
  | add x y hx hy => rw [map_add, hx, hy, map_add, AddMemClass.coe_add, map_add]
end GlobalTheory.MaxIdealTensorPadic
