-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_proof_c5cebb6cc551
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:24.063225+00:00
-- url     : https://prove2.me/submissions/8c47a12f-951d-41f8-803c-57bc182b0806

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_2c.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_pair_not_mem_d752cda3d985
import Theorems.hex_cb.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_flagLineCoord_ne_zero_478f13958dd1
import Theorems.hex_2a.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_chart_pair_be2e5f6a169d
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_95.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_aeval_chartMonoZ_7388c339ad0d
import Theorems.hex_ef.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_aeval_eq_zero_of_mem_938035ac7e4d
import Theorems.hex_88.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chartMonoZ_homog_94b18e153b90
import Theorems.hex_5c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_mem_of_homog_344f22dd36be
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open SegreFlagCutForms
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace SegreFlagCutForms
theorem _root_.solution : SegreFlagCutForms.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hV N E _ _ B B' hB w w' x x' f g hfl M M' a₀ a₀' φ φ' hφ hφ'
    Φ _ _ _ _ e t ht k hk S hS
  classical
  have hInf : Infinite O :=
    Infinite.of_injective _ (pow_injective_of_not_isUnit hϖ.not_isUnit hϖ.ne_zero)
  have hpt : flagClosurePt y w e φ φ' t (k + 1) = pairProjCoord y w φ φ' (flagCoord w e t (k + 1)) := rfl
  choose bH hbH using chart_pair (M := M) y B' w w' e x' hfl.flag' hfl.sameFlag a₀' φ φ' hφ' t k hk
  obtain ⟨β, hβ, hβD⟩ : ∃ β : K → ℕ, (∀ c j, bH c j ≤ β j) ∧ ∀ j, 0 ≤ (β j : ℤ) + (x' ⟨k, hk⟩ j - a₀' j) := by
    refine ⟨fun j => ∑ c, bH c j + (-(x' ⟨k, hk⟩ j - a₀' j)).toNat, fun c j => ?_, fun j => ?_⟩
    · exact le_trans (Finset.single_le_sum (f := fun c => bH c j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)) (Nat.le_add_right _ _)
    · have h1 := Int.self_le_toNat (-(x' ⟨k, hk⟩ j - a₀' j))
      have h2 : ((-(x' ⟨k, hk⟩ j - a₀' j)).toNat : ℤ) ≤
          ((∑ c, bH c j + (-(x' ⟨k, hk⟩ j - a₀' j)).toNat : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_add_left _ _
      beta_reduce
      omega
  set P := pointIdeal O (flagClosurePt y w e φ φ' t (k + 1)) with hPdef
  set τ := flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ with hτdef
  set pt := flagClosurePt y w e φ φ' t (k + 1) with hptdef
  let G : Set (MRing (bundleIdx (bundleIdx ι M) M') O × MRing (bundleIdx (bundleIdx ι M) M') O) :=
    {p | _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog p.1 (Pi.single none 1 + vdeg (fun j => (β j + (x' ⟨k, hk⟩ j - a₀' j)).toNat)) ∧
      _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog p.2 (vdeg β) ∧ aeval pt p.1 = τ * aeval pt p.2}
  have h0 : (0 : MRing (bundleIdx (bundleIdx ι M) M') O × MRing (bundleIdx (bundleIdx ι M) M') O) ∈ G :=
    ⟨isWeightedHomogeneous_zero _ _ _, isWeightedHomogeneous_zero _ _ _, by simp⟩
  have hG : ∀ p ∈ G, ∀ q ∈ G, ∀ r : O, p + r • q ∈ G := by
    intro p hp q hq r
    refine ⟨?_, ?_, ?_⟩
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (add_mem
        ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hp.1)
        (Submodule.smul_mem _ r ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hq.1)))
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (add_mem
        ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hp.2.1)
        (Submodule.smul_mem _ r ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr hq.2.1)))
    · show aeval pt (p.1 + r • q.1) = τ * aeval pt (p.2 + r • q.2)
      rw [map_add, map_add, map_smul, map_smul, hp.2.2, hq.2.2, mul_add, mul_smul_comm]

  have hpair : ∀ (Q : Ideal (MRing (bundleIdx (bundleIdx ι M) M') O)) (c : ∀ j, ι j),
      segreVec y c ≠ 0 → chartMonoZ O M M' c β ∉ Q → ∃ p ∈ G, p.2 ∉ Q := by
    intro Q c hc hcQ
    obtain ⟨s, hs, hsv⟩ := hbH c hc β (hβ c)
    exact ⟨(s, chartMonoZ O M M' c β), ⟨hs, chartMonoZ_homog c β, hsv⟩, hcQ⟩
  have hT : ∀ Q ∈ insert P S, Q.IsPrime ∧
      (∀ a : O, algebraMap O (MRing (bundleIdx (bundleIdx ι M) M') O) a ∈ Q → a = 0) ∧ ∃ p ∈ G, p.2 ∉ Q := by
    intro Q hQ
    rw [MvPolynomial.algebraMap_eq]
    rcases Finset.mem_insert.mp hQ with rfl | hQS
    · refine ⟨RingHom.ker_isPrime _, fun a ha => ?_, ?_⟩
      · have h1 : aeval pt (C a : MRing (bundleIdx (bundleIdx ι M) M') O) = 0 := aeval_eq_zero_of_mem ha
        rw [aeval_C, IsScalarTower.algebraMap_apply O Ω Φ] at h1
        have h2 : algebraMap O Ω a = 0 := (algebraMap Ω Φ).injective (by rw [h1, map_zero])
        have h3 : (C a : MRing ι O) ∈ pointIdeal O y :=
          mem_of_homog (b := 0) (isWeightedHomogeneous_C _ _) (by rw [aeval_C, h2])
        have h4 : a ∈ (pointIdeal O y).comap (C : O →+* MRing ι O) := h3
        rw [hV.noTorsion] at h4
        exact (Submodule.mem_bot O).mp h4
      · choose c hc using hV.multiProj.relevant
        have hY : ∀ j, y ⟨j, c j⟩ ≠ 0 := fun j h0 =>
          hc j (mem_of_homog (isWeightedHomogeneous_X O _ _) (by rw [aeval_X, h0]))
        refine hpair _ c (Finset.prod_ne_zero_iff.mpr fun j _ => hY j) fun hm => ?_
        have h1 := aeval_eq_zero_of_mem hm
        change aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (chartMonoZ O M M' c β) = 0 at h1
        rw [aeval_chartMonoZ] at h1
        exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hY j))
          ((map_eq_zero_iff _ (algebraMap Ω Φ).injective).mp h1)
    · obtain ⟨hQp, hQr, hPQ, hϖQ⟩ := hS Q hQS
      refine ⟨hQp, fun a ha => ?_, ?_⟩
      · by_contra ha0
        obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
        rw [map_mul, map_pow] at ha
        rcases hQp.mem_or_mem ha with h | h
        · exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ h (u.isUnit.map C))
        · exact hϖQ (hQp.mem_of_pow_mem _ h)
      · choose c hc using fun j : K => hQr (some (some j))
        have nz : ∀ j, y ⟨j, c j⟩ ≠ 0 := by
          intro j h0
          refine hc j (hPQ (mem_of_homog (isWeightedHomogeneous_X O _ _) ?_))
          rw [aeval_X]
          show algebraMap Ω Φ (y ⟨j, c j⟩) = 0
          rw [h0, map_zero]
        refine hpair Q c (Finset.prod_ne_zero_iff.mpr fun j _ => nz j) fun hm => ?_
        obtain ⟨j, -, hj⟩ := hQp.prod_mem_iff.mp hm
        exact hc j (hQp.mem_of_pow_mem _ hj)
  obtain ⟨⟨s, h⟩, ⟨hs, hh, hval⟩, hav⟩ := exists_pair_not_mem (R := O) G h0 hG (insert P S) hT
  have hhP : h ∉ P := hav P (Finset.mem_insert_self _ _)
  have hτ : τ ≠ 0 := flagLineCoord_ne_zero w w' e hfl.sameFlag t ht k hk
  have hsP : s ∉ P := by
    intro hm
    have h1 := aeval_eq_zero_of_mem hm
    rw [hval] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hτ h2
    · exact hhP (mem_of_homog hh h2)
  refine ⟨_, _, s, h, hs, hh, ?_, hsP, hhP, hval, fun Q hQ => hav Q (Finset.mem_insert_of_mem hQ)⟩
  funext o
  rcases o with _ | _ | j
  · simp [vdeg, zetaSecond, liftPairDeg]
  · simp [vdeg, zetaSecond, liftPairDeg]
  · have := hβD j
    simp [vdeg, zetaSecond, liftPairDeg, Pi.single_apply]
    omega
end SegreFlagCutForms
end GroundTheory.Heights₂.Heights.NumbersDVR
