-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_proof_244f1ccb0681
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:23.238525+00:00
-- url     : https://prove2.me/submissions/ad7e20b8-fb8e-4190-8bb1-8e3e9aa0b3c3

import Mathlib
import Definitions.hex_22.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestSide
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_05.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RatioMonHomog
import Theorems.hex_af.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_ratioMon_homog_93148587d6d1
import Theorems.hex_47.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_aeval_ratioMon_eb3afe1a6c86
import Theorems.hex_88.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_ratio_eval_29ebc889ff73
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_05.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_secOver_a8c2703bbfce
import Theorems.hex_80.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_mem_span_inv_iff_2bddde79d60d
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_85.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver secOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ResidueGen
theorem _root_.solution : ResidueGen.Statement := by
  intro F _ K _ ι _ Ω _ _ y K' _ _ y' _ R σ hσ hchart β hgen d₀ hd₀
  classical

  have hne : ∀ p : Σ k, ι k, y' p ≠ 0 → y p ≠ 0 := by
    rintro ⟨k, a⟩ hp h0
    obtain ⟨hm, he⟩ := hσ (X ⟨k, a⟩) (X ⟨k, a⟩) _ (ReciprocityTheory.ChartRestriction.G.AI.I1.isMultiHomog_X k a)
      (ReciprocityTheory.ChartRestriction.G.AI.I1.isMultiHomog_X k a) (by simpa [aeval_X] using hp)
    have h0' : (⟨_, hm⟩ : R) = 0 := Subtype.ext (by simp [aeval_X, h0])
    rw [h0', map_zero, aeval_X, div_self hp] at he
    exact zero_ne_one he
  have hy0 : ∀ k, y ⟨k, d₀ k⟩ ≠ 0 := fun k => hne _ (hd₀ k)
  have hG0' : (∏ k, y' ⟨k, d₀ k⟩ ^ (-β k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hd₀ k)
  have hG0 : (∏ k, y ⟨k, d₀ k⟩ ^ (-β k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hy0 k)
  obtain ⟨ext, ext_eq⟩ : ∃ e : Ω → K', ∀ z (hz : z ∈ R), e z = σ ⟨z, hz⟩ :=
    ⟨fun z => if hz : z ∈ R then σ ⟨z, hz⟩ else 0, fun z hz => dif_pos hz⟩
  obtain ⟨a, ha⟩ := ResidueGen.ratioMon_homog (F := F) (ι := ι) β

  have key : ∀ h ∈ secOver F y β, ∀ c : ∀ k, ι k, (∀ k, y' ⟨k, c k⟩ ≠ 0) →
      ∃ hh : h * ∏ k, y ⟨k, c k⟩ ^ (-β k) ∈ R,
        σ ⟨_, hh⟩ = ext (h * ∏ k, y ⟨k, d₀ k⟩ ^ (-β k)) / (∏ k, y' ⟨k, d₀ k⟩ ^ (-β k)) *
          ∏ k, y' ⟨k, c k⟩ ^ (-β k) := by
    intro h hH c hc'
    have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => hne _ (hc' k)
    obtain ⟨h0R, -⟩ := hchart d₀ hd₀ _ ((PowRealises.mem_secOver y β h).mp hH d₀ hy0)
    obtain ⟨hrR, hr⟩ := hσ (ResidueGen.ratioMon β c d₀) (ResidueGen.ratioMon β d₀ c) a (ha c d₀) (ha d₀ c)
      (by
        rw [ResidueGen.aeval_ratioMon]
        exact Finset.prod_ne_zero_iff.mpr fun k _ =>
          mul_ne_zero (pow_ne_zero _ (hc' k)) (pow_ne_zero _ (hd₀ k)))
    have eqΩ := ResidueGen.ratio_eval (F := F) y β c d₀ hc hy0
    have eqK := ResidueGen.ratio_eval (F := F) y' β c d₀ hc' hd₀
    have hprod : h * ∏ k, y ⟨k, c k⟩ ^ (-β k) = (h * ∏ k, y ⟨k, d₀ k⟩ ^ (-β k)) *
        (aeval y (ResidueGen.ratioMon (F := F) β c d₀) / aeval y (ResidueGen.ratioMon (F := F) β d₀ c)) := by
      rw [eqΩ]
      field_simp
    have hmem : h * ∏ k, y ⟨k, c k⟩ ^ (-β k) ∈ R := by
      rw [hprod]
      exact mul_mem h0R hrR
    refine ⟨hmem, ?_⟩
    have hsplit : (⟨_, hmem⟩ : R) = ⟨_, h0R⟩ * ⟨_, hrR⟩ := Subtype.ext hprod
    rw [hsplit, map_mul, hr, eqK, ext_eq _ h0R]
    ring
  refine ⟨fun h => ext (h * ∏ k, y ⟨k, d₀ k⟩ ^ (-β k)) / (∏ k, y' ⟨k, d₀ k⟩ ^ (-β k)),
    fun h hH => key h hH d₀ hd₀, ?_⟩
  intro c hc'
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => hne _ (hc' k)
  have hGc' : (∏ k, y' ⟨k, c k⟩ ^ (-β k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc' k)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨h, hH, rfl⟩
    rw [SetLike.mem_coe, PowRealises.mem_span_inv_iff _ hGc']
    obtain ⟨hh, he⟩ := key h hH c hc'
    obtain ⟨_, hin⟩ := hchart c hc' _ ((PowRealises.mem_secOver y β h).mp hH c hc)
    beta_reduce
    rw [← he]
    exact hin
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    obtain ⟨m, s, hs, hg⟩ := hgen
    obtain ⟨u, hu, hsum⟩ := hg c hc
    choose hUR hUc using fun j => hchart c hc' _ (hu j)
    choose hWR hW using fun j => key (s j) (hs j) c hc'
    have hsumR : (∑ j, (⟨u j, hUR j⟩ : R) * ⟨_, hWR j⟩) = 1 := by
      apply Subtype.ext
      push_cast
      exact hsum
    have hone := congrArg σ hsumR
    rw [map_sum, map_one] at hone
    have h2 : (∑ j, σ ⟨u j, hUR j⟩ *
        (ext (s j * ∏ k, y ⟨k, d₀ k⟩ ^ (-β k)) / (∏ k, y' ⟨k, d₀ k⟩ ^ (-β k)))) *
          (∏ k, y' ⟨k, c k⟩ ^ (-β k)) = 1 := by
      rw [Finset.sum_mul, ← hone]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hW j]
      ring
    rw [← eq_inv_of_mul_eq_one_left h2]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj := Submodule.smul_mem
      (Submodule.span (chartRingOver F y' c)
        ((fun h => ext (h * ∏ k, y ⟨k, d₀ k⟩ ^ (-β k)) / (∏ k, y' ⟨k, d₀ k⟩ ^ (-β k))) ''
          (secOver F y β : Set Ω)))
      (⟨_, hUc j⟩ : chartRingOver F y' c) (Submodule.subset_span (Set.mem_image_of_mem _ (hs j)))
    rwa [Subalgebra.smul_def, smul_eq_mul] at hj
end ResidueGen
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
