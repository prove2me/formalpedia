-- Prove2me | solution 1 for GlobalTheory.DetInv.exists_isMat_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:53.664987+00:00
-- url     : https://prove2.me/submissions/a7488cf4-ebcb-4e6e-8e4e-15ae2552230a

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixOfIntertwiner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (ρ ρ' : Λ → Matrix (Fin h) (Fin h) (Ainf p O)) (e e' : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) (X : Matrix (Fin h) (Fin h) (Ainf p O)) :
    IsFrame ρ e → IsFrame ρ' e' → (∀ l, X * ρ l = ρ' l * X) → ∃ Y, IsMat e e' X Y := by
  intro he he' hX
  let L' : (Fin N → RL p O Λ) →ₗ[Ainf p O] (Fin N → RL p O Λ) :=
    e'.symm.toLinearMap ∘ₗ (Matrix.mulVecLin X) ∘ₗ e.toLinearMap
  have hL' : ∀ w, e' (L' w) = X *ᵥ e w := by
    intro w; simp [L']
  have hl : ∀ (l : Λ) w, L' (((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) • w) = ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) • L' w := by
    intro l w
    apply e'.injective
    rw [hL', he, he', hL', Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec]
  have hs : ∀ (r : RL p O Λ) w, L' (r • w) = r • L' w := by
    intro r w
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
      have : (a ⊗ₜ[ℤ_[p]] l : RL p O Λ) = algebraMap (Ainf p O) (RL p O Λ) a * ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l) := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [this, mul_smul, mul_smul, algebraMap_smul, algebraMap_smul, L'.map_smul, hl]
    | add x y hx hy => rw [add_smul, add_smul, L'.map_add, hx, hy]
  let L : (Fin N → RL p O Λ) →ₗ[RL p O Λ] (Fin N → RL p O Λ) :=
    { toFun := L'
      map_add' := L'.map_add
      map_smul' := hs }
  refine ⟨LinearMap.toMatrix' L, fun w => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hL' w).symm
end GlobalTheory.DetInv
