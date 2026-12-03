-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_pair_not_mem_d752cda3d985
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:06:53.905362+00:00
-- url     : https://prove2.me/submissions/7d0c36f4-d6a5-4b73-bfcd-0273cf7b0202

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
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
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
theorem _root_.solution {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Infinite R]
    (G : Set (A × A)) (h0 : (0 : A × A) ∈ G) (hG : ∀ p ∈ G, ∀ q ∈ G, ∀ t : R, p + t • q ∈ G)
    (T : Finset (Ideal A))
    (hT : ∀ Q ∈ T, Q.IsPrime ∧ (∀ a : R, algebraMap R A a ∈ Q → a = 0) ∧ ∃ p ∈ G, p.2 ∉ Q) :
    ∃ p ∈ G, ∀ Q ∈ T, p.2 ∉ Q := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, h0, by simp⟩
  | @insert Q₀ T _ ih =>
    obtain ⟨x, hx, hxT⟩ := ih fun Q h => hT Q (Finset.mem_insert_of_mem h)
    obtain ⟨hQ₀, hC₀, y, hy, hyQ₀⟩ := hT Q₀ (Finset.mem_insert_self _ _)
    have hsub : ∀ Q ∈ T, {t : R | x.2 + algebraMap R A t * y.2 ∈ Q}.Subsingleton := by
      intro Q hQT t ht t' ht'
      obtain ⟨hQ, hCQ, -⟩ := hT Q (Finset.mem_insert_of_mem hQT)
      have hd : algebraMap R A (t - t') * y.2 ∈ Q := by
        have h := Q.sub_mem ht ht'
        rw [map_sub]
        convert h using 1
        ring
      rcases hQ.mem_or_mem hd with h | h
      · exact sub_eq_zero.mp (hCQ _ h)
      · exact absurd (by simpa using Q.sub_mem ht (Q.mul_mem_left (algebraMap R A t) h)) (hxT Q hQT)
    have hfin : (insert 0 (⋃ Q ∈ T, {t : R | x.2 + algebraMap R A t * y.2 ∈ Q})).Finite :=
      (T.finite_toSet.biUnion fun Q hQ => (hsub Q hQ).finite).insert 0
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset hfin.toFinset
    simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_setOf_eq,
      not_or, not_exists] at ht
    obtain ⟨ht0, htT⟩ := ht
    have hsnd : (x + t • y).2 = x.2 + algebraMap R A t * y.2 := by
      rw [Prod.snd_add, Prod.smul_snd, Algebra.smul_def]
    by_cases hxQ₀ : x.2 ∈ Q₀
    · refine ⟨x + t • y, hG x hx y hy t, fun Q hQ => ?_⟩
      rw [hsnd]
      rcases Finset.mem_insert.mp hQ with rfl | hQT
      · intro h
        have h' : algebraMap R A t * y.2 ∈ Q := by simpa using Q.sub_mem h hxQ₀
        rcases hQ₀.mem_or_mem h' with h'' | h''
        · exact ht0 (hC₀ _ h'')
        · exact hyQ₀ h''
      · exact htT Q hQT
    · refine ⟨x, hx, fun Q hQ => ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQT
      · exact hxQ₀
      · exact hxT Q hQT
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
