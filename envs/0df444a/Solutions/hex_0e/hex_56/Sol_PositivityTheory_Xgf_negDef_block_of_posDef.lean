-- Prove2me | solution 1 for PositivityTheory.Xgf.negDef_block_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:58:49.846344+00:00
-- url     : https://prove2.me/submissions/59207332-c79f-4144-b0de-6dc505439567

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_c9.hex_69.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_UltrametricNormProdSubLt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (p q : ℕ) (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ) (C : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ), A.PosDef → B.IsHermitian → (-(C * Matrix.fromBlocks A 0 0 B * Cᴴ)).PosDef → (-B).PosDef := by
  intro p q A B C hA hB hC
  let C1 : Matrix (Fin q) (Fin p) ℂ := fun a i => C a (Sum.inl i)
  let C2 : Matrix (Fin q) (Fin q) ℂ := fun a i => C a (Sum.inr i)
  have hsplit : C * Matrix.fromBlocks A 0 0 B * Cᴴ = C1 * A * C1ᴴ + C2 * B * C2ᴴ := by
    have hCe : C = Matrix.fromCols C1 C2 := by ext a (i | i) <;> rfl
    rw [hCe, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hP : (C2 * (-B) * C2ᴴ).PosDef := by
    have e : C2 * (-B) * C2ᴴ = -(C * Matrix.fromBlocks A 0 0 B * Cᴴ) + C1 * A * C1ᴴ := by
      rw [hsplit]; noncomm_ring
    rw [e]
    exact hC.add_posSemidef (hA.posSemidef.mul_mul_conjTranspose_same C1)
  have hinj : Function.Injective (C2ᴴ).mulVec := by
    intro x y hxy
    by_contra hne
    have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
    have h0 : (C2ᴴ) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have := hP.dotProduct_mulVec_pos hz
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hU : IsUnit (C2ᴴ) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hG : C2ᴴ * (C2ᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hGinj : Function.Injective ((C2ᴴ)⁻¹).mulVec := fun x y hxy => by
    have := congrArg (C2ᴴ).mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec, Matrix.one_mulVec] at this
  have key := hP.conjTranspose_mul_mul_same (B := (C2ᴴ)⁻¹) hGinj
  have h1 : ((C2ᴴ)⁻¹)ᴴ * C2 = 1 := by
    have := congrArg Matrix.conjTranspose hG
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at this
  have e : ((C2ᴴ)⁻¹)ᴴ * (C2 * -B * C2ᴴ) * (C2ᴴ)⁻¹ = -B := by
    calc ((C2ᴴ)⁻¹)ᴴ * (C2 * -B * C2ᴴ) * (C2ᴴ)⁻¹ = (((C2ᴴ)⁻¹)ᴴ * C2) * -B * (C2ᴴ * (C2ᴴ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = -B := by rw [h1, hG, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at key
end PositivityTheory.Xgf
