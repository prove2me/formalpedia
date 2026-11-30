-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.norm_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:20.374473+00:00
-- url     : https://prove2.me/submissions/3c32ced1-ff42-4731-b255-29f0bab6f340

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
import Theorems.hex_4e.hex_33.Thm_GlobalTheory_CompanionTheory_NormOnto_norm_fixed
import Theorems.hex_3f.hex_92.Thm_GlobalTheory_CompanionTheory_NormOnto_norm_mod_max
import Theorems.hex_02.hex_28.Thm_GlobalTheory_CompanionTheory_NormOnto_fixed_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.N1 := by
  intro κ κ' A _ _ _ _ _ _ _ _ _ ℓ τ hℓ hτ hfix hdual a
  obtain ⟨x, y, hxy⟩ := hdual
  classical
  by_cases hκ' : Subsingleton κ'
  · haveI : Subsingleton (κ' ⊗[κ] A) := by
      refine ⟨fun p q => ?_⟩
      have hz : ∀ s : κ' ⊗[κ] A, s = 0 := by
        intro s
        induction s with
        | zero => rfl
        | tmul z b => rw [Subsingleton.elim z 0, TensorProduct.zero_tmul]
        | add u v hu hv => rw [hu, hv, add_zero]
      rw [hz p, hz q]
    exact ⟨1, Subsingleton.elim _ _⟩
  haveI : Nontrivial κ' := not_subsingleton_iff_nontrivial.1 hκ'
  haveI : Finite κ' := Module.finite_of_finite κ
  haveI : Finite (κ' ⊗[κ] A) := Module.finite_of_finite κ
  let T : RingAut (κ' ⊗[κ] A) :=
    (Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[κ] A)).toRingEquiv
  have hT1 : ∀ (z : κ') (b : A), T (z ⊗ₜ[κ] b) = τ z ⊗ₜ[κ] b := fun z b => rfl
  have hTm : ∀ (i : ℕ) (z : κ') (b : A), (T ^ i) (z ⊗ₜ[κ] b) = (τ ^ i) z ⊗ₜ[κ] b := by
    intro i
    induction i with
    | zero => intro z b; rfl
    | succ i ih =>
      intro z b
      rw [pow_succ', pow_succ']
      show T ((T ^ i) _) = τ ((τ ^ i) z) ⊗ₜ[κ] b
      rw [ih, hT1]
  have hTi : ∀ (i : ℕ) (s : κ' ⊗[κ] A),
      Algebra.TensorProduct.map ((τ ^ i : κ' ≃ₐ[κ] κ').toAlgHom) (AlgHom.id κ A) s = (T ^ i) s := by
    intro i s
    induction s with
    | zero => simp
    | tmul z b => rw [hTm]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  have hT : T ^ ℓ = 1 := by
    ext s
    rw [← hTi, hτ]
    induction s with
    | zero => simp
    | tmul z b => rfl
    | add u v hu hv => rw [map_add, hu, hv]; rfl
  have hXY : ∀ j < ℓ, ∑ i, (x i ⊗ₜ[κ] (1 : A)) * (T ^ j) (y i ⊗ₜ[κ] (1 : A)) =
      if j = 0 then 1 else 0 := by
    intro j hj
    have h := congrArg (fun z : κ' => z ⊗ₜ[κ] (1 : A)) (hxy j hj)
    simp only [TensorProduct.sum_tmul] at h
    simp only [hTm, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h]
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ _
  have haU : IsUnit ((1 : κ') ⊗ₜ[κ] (a : A)) :=
    a.isUnit.map (Algebra.TensorProduct.includeRight : A →ₐ[κ] κ' ⊗[κ] A)
  obtain ⟨c, hc⟩ := norm_mod_max T ℓ hℓ hT ℓ (fun i => x i ⊗ₜ[κ] (1 : A))
    (fun i => y i ⊗ₜ[κ] (1 : A)) hXY _ haU (by rw [hT1, map_one])
  refine ⟨c, ?_⟩
  simp only [hTi]
  rw [Algebra.TensorProduct.includeRight_apply, ← sub_eq_zero]
  set z := ∏ i ∈ range ℓ, (T ^ i) (c : κ' ⊗[κ] A) - (1 : κ') ⊗ₜ[κ] (a : A) with hz
  have hzfix : T z = z := by
    rw [hz, map_sub, norm_fixed T ℓ hℓ hT, hT1, map_one]
  obtain ⟨t, ht⟩ := fixed_tensor τ hfix z (by
    have := hTi 1 z
    rw [pow_one, pow_one] at this
    exact this.trans hzfix)
  have hznil : IsNilpotent z := by
    have hj : z ∈ (⊥ : Ideal (κ' ⊗[κ] A)).jacobson := by
      rw [Ideal.jacobson, Ideal.mem_sInf]
      rintro M ⟨-, hM⟩
      exact hc M hM
    rw [IsArtinianRing.jacobson_eq_radical] at hj
    obtain ⟨k, hk⟩ := hj
    exact ⟨k, by simpa using hk⟩
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : A →ₐ[κ] κ' ⊗[κ] A) :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective κ κ')
  have htn : IsNilpotent t := by
    obtain ⟨k, hk⟩ := hznil
    refine ⟨k, hinj ?_⟩
    rw [map_pow, map_zero, Algebra.TensorProduct.includeRight_apply, ← ht, hk]
  have ht0 : t = 0 := htn.eq_zero
  rw [ht, ht0, TensorProduct.tmul_zero]
end GlobalTheory.CompanionTheory.NormOnto
