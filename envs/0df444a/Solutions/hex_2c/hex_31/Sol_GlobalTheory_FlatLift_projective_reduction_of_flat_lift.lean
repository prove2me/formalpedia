-- Prove2me | solution 1 for GlobalTheory.FlatLift.projective_reduction_of_flat_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:24:45.562166+00:00
-- url     : https://prove2.me/submissions/26a2e08f-c73b-4a73-a4b1-57b2650e25c0

import Mathlib
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLeStatement
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationMaximalIdealEqSpanNilpotentArtinianStatement
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedModuleMemAnnSpanSmulTopStatement
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerSmulLeIdealSmulOfFreeStatement
import Definitions.hex_1d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUniformiserAbovePrimeStatement
import Definitions.hex_82.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReducedStatement
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModPStatement
import Definitions.hex_f3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorLiftOfMulEqPStatement
import Definitions.hex_41.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjectiveTensorSemilinearStatement
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveReductionOfFlatLift
import Theorems.hex_74.hex_0a.Thm_GlobalTheory_FlatLift_projective_of_nilpotent_of_reduced_quotient
import Theorems.hex_e3.hex_51.Thm_GlobalTheory_T_annihilator_lift_of_mul_eq_p_alt
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_T_exists_global_uniformizer_above_prime
import Theorems.hex_4d.hex_98.Thm_GlobalTheory_T_finite_of_surjective_semilinear_tensor
import Theorems.hex_40.hex_69.Thm_GlobalTheory_T_isReduced_field_tensor_int_finite_reduced
import Theorems.hex_42.hex_5c.Thm_GlobalTheory_T_isReduced_quot_tensor_of_reduced_mod_p
import Theorems.hex_99.hex_52.Thm_GlobalTheory_T_mem_span_smul_of_smul_eq_zero_of_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatLift
namespace GlobalTheory.FlatLift
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (Λ : Type) [CommRing Λ] (k : Type) [Field k] (π : Λ →+* k), Function.Surjective π → RingHom.ker π = Ideal.span {(p : Λ)} → (p : Λ) ^ 2 = 0 → (∀ x : Λ, (p : Λ) * x = 0 → x ∈ Ideal.span {(p : Λ)}) → ∀ (M : Type 1) [AddCommGroup M] [Module Λ M] [Module (Λ ⊗[ℤ] 𝓞 F) M] [IsScalarTower Λ (Λ ⊗[ℤ] 𝓞 F) M], Module.Finite Λ M → Module.Free Λ M → ∀ (N : Type 1) [AddCommGroup N] [Module (k ⊗[ℤ] 𝓞 F) N] (f : M →ₛₗ[(Algebra.TensorProduct.map π.toIntAlgHom (AlgHom.id ℤ (𝓞 F))).toRingHom] N), Function.Surjective f → (∀ m, f m = 0 → m ∈ (RingHom.ker π) • (⊤ : Submodule Λ M)) → Module.Projective (k ⊗[ℤ] 𝓞 F) N := by
  intro p _ F _ _ Λ _ k _ π hπ hker hp2 hann M _ _ _ _ hfin hfree N _ _ f hf hkerf
  have hpk : (p : k) = 0 := by
    have : (p : Λ) ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span rfl
    simpa using this
  have hkerp := GlobalTheory.T.mem_span_smul_of_smul_eq_zero_of_free Λ (p : Λ) hann M hfree
  have hkerf' : ∀ m, f m = 0 → m ∈ Ideal.span {(p : Λ)} • (⊤ : Submodule Λ M) := by
    intro m hm; rw [← hker]; exact hkerf m hm
  obtain ⟨ϖ, z, hϖz, ⟨n0, hn0⟩, hred⟩ := GlobalTheory.T.exists_global_uniformizer_above_prime p F
  haveI : IsArtinianRing (k ⊗[ℤ] 𝓞 F) := IsArtinianRing.of_finite k (k ⊗[ℤ] 𝓞 F)
  haveI : Module.Finite (k ⊗[ℤ] 𝓞 F) N := GlobalTheory.T.finite_of_surjective_semilinear_tensor Λ k π (𝓞 F) M hfin N f hf
  have hnil : IsNilpotent ((1 : k) ⊗ₜ[ℤ] ϖ) := by
    refine ⟨n0, ?_⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hn0
    rw [Algebra.TensorProduct.tmul_pow, one_pow, ← hy, mul_comm, ← nsmul_eq_mul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', nsmul_eq_mul, mul_one, hpk,
      TensorProduct.zero_tmul]
  have hfinQ : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F), ϖ}) := by
    have hne : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
      simp [Ideal.span_singleton_eq_bot, (Fact.out : p.Prime).ne_zero]
    haveI : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
    exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective
      (Ideal.span_mono (by simp : ({(p : 𝓞 F)} : Set (𝓞 F)) ⊆ {(p : 𝓞 F), ϖ})))
  have hredD := GlobalTheory.T.isReduced_quot_tensor_of_reduced_mod_p (𝓞 F) k p ϖ hpk (GlobalTheory.T.isReduced_field_tensor_int_finite_reduced _ k)
  have hannN := GlobalTheory.T.annihilator_lift_of_mul_eq_p_alt p (𝓞 F) Λ k π hpk hp2 M hkerp N f hf hkerf' ϖ z hϖz
  exact projective_of_nilpotent_of_reduced_quotient _ _ hnil hredD N hannN
end GlobalTheory.FlatLift
