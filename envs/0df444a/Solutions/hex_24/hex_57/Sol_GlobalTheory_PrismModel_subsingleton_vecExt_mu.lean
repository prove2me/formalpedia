-- Prove2me | solution 1 for GlobalTheory.PrismModel.subsingleton_vecExt_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:43:30.769425+00:00
-- url     : https://prove2.me/submissions/3015ead9-c71b-4f0a-96af-9aef6cbd944e

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Theorems.hex_0c.hex_21.Thm_GlobalTheory_PrismModel_exists_cobOne_of_integral
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_96.hex_a1.Thm_GlobalTheory_PDivGroup_eq_zero_of_cobOne_eq_zero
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
variable {p : ℕ} [Fact p.Prime]
private theorem coeff_zero_one_eq_one (n : ℕ) :
    (Finsupp.lapply (0 : ZMod (p ^ n)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv O).toLinearMap :
      (PDivGroup.mu p O).A n →ₗ[O] O) 1 = 1 := by
  simp
private theorem coeff_zero_lTensor_comul_eq_smul_one (n : ℕ) (a : (PDivGroup.mu p O).A n) :
    TensorProduct.rid O _ ((Finsupp.lapply (0 : ZMod (p ^ n)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv O).toLinearMap :
      (PDivGroup.mu p O).A n →ₗ[O] O).lTensor _ (comul a)) =
      (Finsupp.lapply (0 : ZMod (p ^ n)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv O).toLinearMap :
      (PDivGroup.mu p O).A n →ₗ[O] O) a • 1 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_smul]
  | single g r =>
    by_cases hg : g = 0
    · subst hg
      simp
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one]
    · simp [hg]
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
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PrismModel
theorem _root_.solution [IsDomain O] (hp : (p : O) ≠ 0) :
    Subsingleton (PDivGroup.mu p O).VecExt := by
  have hb : ∀ c : (PDivGroup.mu p O).cocycles, ∀ n,
      ∃ b : (PDivGroup.mu p O).A n, cobOne O _ b = c.1 n := fun c n =>
    exists_cobOne_of_integral (A := (PDivGroup.mu p O).A n)
      (Finsupp.lapply (0 : ZMod (p ^ n)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv O).toLinearMap)
      (coeff_zero_one_eq_one n) (coeff_zero_lTensor_comul_eq_smul_one n) (mem_symCocycles.1 (c.2 n).1).1
  have hsurj : ∀ c : (PDivGroup.mu p O).cocycles, c ∈ LinearMap.range (PDivGroup.mu p O).cob := by
    intro c
    choose b hb' using hb c
    have hres : ∀ n, (PDivGroup.mu p O).res n (b (n + 1)) = b n := by
      intro n
      rw [← sub_eq_zero]
      apply (PDivGroup.mu p O).eq_zero_of_cobOne_eq_zero hp n
      rw [map_sub, ← pullTwo_cobOne, hb', hb', (c.2 n).2, sub_self]
    exact ⟨⟨b, hres⟩, Subtype.ext (funext fun n => hb' n)⟩
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H x =>
  induction y using Submodule.Quotient.induction_on with
  | H y =>
  exact (Submodule.Quotient.eq _).2 (hsurj _)
end GlobalTheory.PrismModel
