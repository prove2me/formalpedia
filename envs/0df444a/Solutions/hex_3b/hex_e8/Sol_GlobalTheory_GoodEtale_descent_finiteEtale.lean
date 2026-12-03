-- Prove2me | solution 1 for GlobalTheory.GoodEtale.descent_finiteEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:42:12.687004+00:00
-- url     : https://prove2.me/submissions/07f21ba7-8887-4416-b88b-6138e1e7efc1

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_d5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HartTensorOfFlatStatement
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfGaloisTraceRelationStatement
import Definitions.hex_ed.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisComparisonMapInjectiveOfFlatStatement
import Definitions.hex_41.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisElementDvdOfFormallyUnramifiedStatement
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationAtPrimeTensorOfLowHeightStatement
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulDvdOfLocalizationAtPrimeTensorStatement
import Definitions.hex_11.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleOfGaloisDescentHartogs
import Theorems.hex_d3.hex_9c.Thm_GlobalTheory_GoodEtale_noTorsion_of_faithfullyFlat_point
import Theorems.hex_30.hex_94.Thm_GlobalTheory_GoodEtale_hart_of_local
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_GoodEtale_galMap_galElt
import Theorems.hex_34.hex_e9.Thm_GlobalTheory_GoodEtale_galMap_tmul
import Theorems.hex_02.hex_70.Thm_GlobalTheory_T_etale_localizationAtPrime_tensor_of_low_height
import Theorems.hex_f6.hex_44.Thm_GlobalTheory_T_finite_of_galois_trace_relation
import Theorems.hex_5f.hex_9d.Thm_GlobalTheory_T_galoisComparisonMap_injective_of_flat
import Theorems.hex_20.hex_27.Thm_GlobalTheory_T_galoisElement_dvd_of_formallyUnramified
import Theorems.hex_5a.hex_14.Thm_GlobalTheory_T_hart_baseChange_of_flat
import Theorems.hex_e4.hex_95.Thm_P2M_GlobalTheory_T_exists_smul_dvd_of_localization_atPrime_tensor__4e4cdeb98c85
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GoodEtale.galMap_tmul



set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GoodEtale
namespace GlobalTheory.GoodEtale
theorem _root_.solution : ∀ (A R C O : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing R] [CommRing C] [Algebra R C] [CommRing O] [Algebra R O] [Module.FaithfullyFlat R O]
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (act : G →* (C ≃ₐ[R] C)) (T : C →ₗ[R] R),
    (∀ c, algebraMap R C (T c) = ∑ g, act g c) →
    ∀ (a : A), a ≠ 0 → ∀ (n : ℕ) (x y : Fin n → C),
      (∀ g, ∑ i, x i * act g (y i) = if g = 1 then algebraMap R C (algebraMap A R a) else 0) →
    GlobalTheory.GoodEtale.TorsionFreeOver A R C → GlobalTheory.GoodEtale.Hart A R C → GlobalTheory.GoodEtale.EtaleLow A R C →
    Nonempty (C →ₐ[R] O) →
    Module.Finite R C ∧ Algebra.Etale R C := by
  intro A R C O _ _ _ _ _ _ _ _ _ _ _ G _ _ _ act T hT a ha n x y hxy hTF hH hE hσ
  obtain ⟨σ⟩ := hσ
  refine ⟨GlobalTheory.T.finite_of_galois_trace_relation A R C G act T hT a ha n x y hxy hTF, ?_⟩
  letI : Algebra A O := ((algebraMap R O).comp (algebraMap A R)).toAlgebra
  haveI : IsScalarTower A R O := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hHO : Hart A O (O ⊗[R] C) := GlobalTheory.T.hart_baseChange_of_flat A R C O hH
  set b := algebraMap A R a with hb
  have hdiv : ∀ h : G, ∃ m' : O ⊗[R] C, galElt act σ x y h = algebraMap R O b • m' := by
    intro h
    refine hart_of_local A O (O ⊗[R] C) hHO a ha (galElt act σ x y h) ?_
    intro Q hQ hht
    haveI := hQ
    haveI : Algebra.Etale (Localization.AtPrime Q) (Localization.AtPrime Q ⊗[R] C) :=
      GlobalTheory.T.etale_localizationAtPrime_tensor_of_low_height A R C O Q hE (by first | exact hht | (rw [Ideal.comap_comap]; exact hht))
    let σQ : C →ₐ[R] Localization.AtPrime Q := (IsScalarTower.toAlgHom R O _).comp σ
    have hinj := GlobalTheory.T.galoisComparisonMap_injective_of_flat A R C (Localization.AtPrime Q) G act T hT a ha n x y hxy hTF σQ
    obtain ⟨m'', hm''⟩ := GlobalTheory.T.galoisElement_dvd_of_formallyUnramified R C (Localization.AtPrime Q) G act b n x y hxy σQ hinj h
    have hcomp : (IsScalarTower.toAlgHom R O (Localization.AtPrime Q)).toLinearMap.rTensor C
        (galElt act σ x y h) = galElt act σQ x y h := by
      simp [galElt, map_sum, σQ]
    obtain ⟨s, hs, m', hm'⟩ := GlobalTheory.T.exists_smul_dvd_of_localization_atPrime_tensor' R C O Q b _ ⟨m'', hcomp.trans hm''⟩
    exact ⟨s, hs, m', hm'⟩
  have key : ∀ h, ∃ m, galMap act σ m = Pi.single h 1 := by
    intro h
    obtain ⟨m', hm'⟩ := hdiv h
    refine ⟨m', ?_⟩
    have h1 := galMap_galElt act σ x y b (by simpa [hb] using hxy) h
    rw [hm', map_smul] at h1
    funext g
    have h2 := congrFun h1 g
    refine sub_eq_zero.mp (noTorsion_of_faithfullyFlat_point A R C O ⟨σ⟩ hTF a ha _ ?_)
    rw [mul_sub]
    by_cases hg : g = h
    · subst hg; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h2 ⊢; rw [h2]; simp [hb]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hg] at h2 ⊢; rw [h2]; simp
  have hsurj : Function.Surjective (galMap act σ) := by
    intro v
    choose m hm using key
    refine ⟨∑ h, v h • m h, ?_⟩
    rw [map_sum]
    simp only [map_smul, hm]
    funext g
    simp [Finset.sum_apply, Pi.single_apply]
  let e := AlgEquiv.ofBijective (galMap act σ)
    ⟨GlobalTheory.T.galoisComparisonMap_injective_of_flat A R C O G act T hT a ha n x y hxy hTF σ, hsurj⟩
  haveI : Algebra.Etale O (O ⊗[R] C) := Algebra.Etale.of_equiv e.symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat O
end GlobalTheory.GoodEtale
