-- Prove2me | solution 1 for GlobalTheory.PrismModel.exists_cobOne_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:25:57.927967+00:00
-- url     : https://prove2.me/submissions/8a665642-e32c-4b99-93c1-053fe8a6867a

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply


section
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
namespace GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
section Eps
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
end Eps
section Mu
variable {O A : Type} [CommRing O] [CommRing A] [Bialgebra O A]
private theorem lTensor_rid_one_tmul_eq_one_tmul_rid (s : A →ₗ[O] O) (c : A ⊗[O] A) :
    LinearMap.lTensor A ((TensorProduct.rid O A).toLinearMap ∘ₗ s.lTensor A) (1 ⊗ₜ c) =
      1 ⊗ₜ TensorProduct.rid O A (s.lTensor A c) := by
  rw [LinearMap.lTensor_tmul]
  rfl
private theorem lTensor_rid_assoc_tmul_eq_smul (s : A →ₗ[O] O) (t : A ⊗[O] A) (y : A) :
    LinearMap.lTensor A ((TensorProduct.rid O A).toLinearMap ∘ₗ s.lTensor A)
      (TensorProduct.assoc O A A A (t ⊗ₜ y)) = s y • t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [TensorProduct.tmul_smul]
  | add t₁ t₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂, smul_add]
private theorem lTensor_rid_assoc_rTensor_comul_eq_comul_rid (s : A →ₗ[O] O) (c : A ⊗[O] A) :
    LinearMap.lTensor A ((TensorProduct.rid O A).toLinearMap ∘ₗ s.lTensor A)
      (TensorProduct.assoc O A A A (comul.rTensor A c)) =
      comul (TensorProduct.rid O A (s.lTensor A c)) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, lTensor_rid_assoc_tmul_eq_smul]
    simp
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem lTensor_rid_assoc_lTensor_comul_eq_tmul_one (s : A →ₗ[O] O)
    (hs : ∀ a, TensorProduct.rid O A (s.lTensor A (comul a)) = s a • 1) (c : A ⊗[O] A) :
    LinearMap.lTensor A ((TensorProduct.rid O A).toLinearMap ∘ₗ s.lTensor A)
      (comul.lTensor A c) = TensorProduct.rid O A (s.lTensor A c) ⊗ₜ 1 := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hs]
    simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂, TensorProduct.add_tmul]
private theorem lTensor_rid_flip_one_eq_self_of_apply_one (s : A →ₗ[O] O) (h1 : s 1 = 1) (c : A ⊗[O] A) :
    LinearMap.lTensor A ((TensorProduct.rid O A).toLinearMap ∘ₗ s.lTensor A)
      (((TensorProduct.mk O A A).flip 1).lTensor A c) = c := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [h1]
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
variable {p : ℕ} [Fact p.Prime]
end Mu
end GlobalTheory.PrismModel
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {O A : Type} [CommRing O] [CommRing A] [Bialgebra O A]
namespace GlobalTheory.PrismModel
theorem _root_.solution (s : A →ₗ[O] O) (h1 : s 1 = 1)
    (hs : ∀ a, TensorProduct.rid O A (s.lTensor A (comul a)) = s a • 1)
    {c : A ⊗[O] A} (hc : cobTwo O A c = 0) : ∃ b, cobOne O A b = c := by
  refine ⟨-(TensorProduct.rid O A (s.lTensor A c)), ?_⟩
  have key := congrArg (LinearMap.lTensor A ((TensorProduct.rid O A).toLinearMap ∘ₗ s.lTensor A)) hc
  rw [map_zero, cobTwo_apply, map_sub, map_add, map_sub, lTensor_rid_one_tmul_eq_one_tmul_rid, lTensor_rid_assoc_rTensor_comul_eq_comul_rid,
    lTensor_rid_assoc_lTensor_comul_eq_tmul_one s hs, lTensor_rid_flip_one_eq_self_of_apply_one s h1, sub_eq_zero] at key
  rw [map_neg, cobOne_apply]
  refine Eq.trans ?_ key
  abel
end GlobalTheory.PrismModel
