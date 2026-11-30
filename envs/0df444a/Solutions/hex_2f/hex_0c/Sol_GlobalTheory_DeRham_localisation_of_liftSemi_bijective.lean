-- Prove2me | solution 1 for GlobalTheory.DeRham.localisation_of_liftSemi_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:04.70078+00:00
-- url     : https://prove2.me/submissions/4fe10d71-3036-4044-bc96-fac086e02d27

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_1d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearLiftBijectiveLocalization
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open GlobalTheory.DeRham TensorProduct
open GlobalTheory
namespace GlobalTheory
namespace DeRham
theorem _root_.solution :
    ∀ {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (f : R) [IsLocalization.Away f R']
      {M M' : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
      (ρ : M →ₛₗ[algebraMap R R'] M'), Function.Bijective (GlobalTheory.DeRham.liftSemi ρ) →
      (∀ m' : M', ∃ (n : ℕ) (x : M), algebraMap R R' f ^ n • m' = ρ x) ∧
        ∀ x : M, ρ x = 0 → ∃ n : ℕ, f ^ n • x = 0 := by
  intro R R' _ _ _ f _ M M' _ _ _ _ ρ hρ
  have hloc : IsLocalizedModule (Submonoid.powers f) (TensorProduct.mk R R' M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) R' _).2
      (TensorProduct.isBaseChange R M R')
  refine ⟨fun m' ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hρ.2 m'
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, h⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (TensorProduct.mk R R' M 1) z
    refine ⟨n, x, ?_⟩
    have h' : (algebraMap R R' f ^ n) • z = (1 : R') ⊗ₜ[R] x := by
      rw [← map_pow, algebraMap_smul]
      exact h
    rw [← map_smul, h', liftSemi_tmul, one_smul]
  · have h0 : TensorProduct.mk R R' M 1 x = TensorProduct.mk R R' M 1 0 := by
      apply hρ.1
      simp [hx]
    obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) h0
    exact ⟨n, by simpa [Submonoid.smul_def] using h⟩
end DeRham
end GlobalTheory
