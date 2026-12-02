-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_full_50e0e843c7fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:37.303618+00:00
-- url     : https://prove2.me/submissions/c377e8f4-9fc8-419c-b7b5-9b560ffb7009

import Mathlib
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Theorems.hex_80.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_degree_zero_cell_eq_chart_7d64faee6bb9
import Theorems.hex_31.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_constD_const_0e951119cf53
import Theorems.hex_d7.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_good_chart_5cc08397342e
import Theorems.hex_18.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_evMap_cechD_77cfd0bad789
import Theorems.hex_ac.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_ev_agree_88e1f0f591ad
import Theorems.hex_9b.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_aeval_ratio_cellMon_de20fd589db5
import Theorems.hex_8c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_aeval_homog_eq_f8f478ce4fa7
import Theorems.hex_8e.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_exists_lift_097ca8f21ec6
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_55.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_mem_locPart_749103357512
import Theorems.hex_30.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_constD_congr_c9c09787e5ff
import Theorems.hex_90.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_subsingleton_of_bad_fc33443a72c3
import Theorems.hex_e6.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_aeval_div_mem_chartRing_c6bc3cff457f
import Theorems.hex_55.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_cechD_mem_locPart_a8d8de465353
import Theorems.hex_a3.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_evMap_injOn_b46d35e9a0b7
import Theorems.hex_b4.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_evMap_mk_b4fe69791d4f
import Theorems.hex_aa.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_exists_rep_0279e5a6fd15
import Theorems.hex_d1.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_subsingleton_of_bad_88f693536a0a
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc mIdealOver
  chartRingOver quotPart secOver GlobalSectionsComparisonStatement)
noncomputable section
open HZeroRowPlaceData
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace HZeroRowPlaceData
theorem _root_.solution : GlobalSectionsComparisonStatement := by
  intro S _ K _ _ ι _ _ Ω _ _ y n hy
  choose c₀ hc₀ using hy
  have hg₀ : Good y (cell0 c₀).1 := good_chart hc₀
  let Z := cechZc ι (quotPart S (mIdealOver S y)) n 0
  let φ : ↥Z →ₗ[S] Ω := (evMap y (cell0 c₀).1).comp ((LinearMap.proj (R := S)
    (φ := fun I : Cell K ι 0 => LocalizedModule (cellMon S I.1) (MRingOver S ι ⧸ mIdealOver S y)) (cell0 c₀)).comp
      Z.subtype)
  have hφ : ∀ z : ↥Z, φ z = evMap y (cell0 c₀).1 (z.1 (cell0 c₀)) := fun z => rfl
  have hZ : ∀ z : ↥Z, (∀ I : Cell K ι 0, z.1 I ∈
      locPart ι (quotPart S (mIdealOver S y)) (cellMon S I.1) n) ∧ cechD S ι _ 0 z.1 = 0 := by
    intro z
    obtain ⟨hC, hK⟩ := Submodule.mem_inf.mp z.2
    exact ⟨fun I => Submodule.mem_pi.mp hC I (Set.mem_univ _), hK⟩
  have hagree : ∀ (z : ↥Z) (c : ∀ k, ι k), (∀ k, y ⟨k, c k⟩ ≠ 0) →
      φ z = evMap y (cell0 c).1 (z.1 (cell0 c)) :=
    fun z c hc => ev_agree (hZ z).2 hc₀ hc
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz0
    apply Subtype.ext
    funext I
    obtain ⟨c, rfl⟩ := degree_zero_cell_eq_chart I
    show z.1 (cell0 c) = 0
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · refine evMap_injOn y (I := (cell0 c).1) (good_chart hc) n ((hZ z).1 (cell0 c)) (Submodule.zero_mem _) ?_
      rw [map_zero, ← hagree z c hc, hz0]
    · push Not at hc
      obtain ⟨k, hk⟩ := hc
      have := subsingleton_of_bad (S := S) (I := chart c) (Finset.mem_singleton_self (c k)) hk
      exact @Subsingleton.elim _ this _ _
  · apply le_antisymm
    · rintro x ⟨z, rfl⟩
      simp only [secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
        Subalgebra.mem_toSubmodule]
      intro c hc
      rw [hagree z c hc]
      obtain ⟨g, t, a, ht, hg, hd, he⟩ := exists_rep ((hZ z).1 (cell0 c))
      rw [he, evMap_mk y (I := (cell0 c).1) (good_chart hc)]
      rcases hd with hd | rfl
      · have ht1 : aeval y (t : MRingOver S ι) = ∏ k, y ⟨k, c k⟩ ^ a k := by
          rw [aeval_homog_eq hc ht, aeval_ratio_cellMon hc t.2, mul_one]
        have hP : ∀ k, y ⟨k, c k⟩ ^ ((n k + (a k : ℤ)).toNat) = y ⟨k, c k⟩ ^ a k * y ⟨k, c k⟩ ^ n k := by
          intro k
          rw [← zpow_natCast, Int.toNat_of_nonneg (hd k), zpow_add₀ (hc k), ← zpow_natCast]
          ring
        have hPa : ∏ k, y ⟨k, c k⟩ ^ a k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
        have hPn : ∏ k, y ⟨k, c k⟩ ^ n k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
        have hmem := aeval_div_mem_chartRing y c hg
        convert hmem using 1
        rw [Finset.prod_congr rfl fun k _ => hP k, Finset.prod_mul_distrib, ht1]
        simp only [zpow_neg, Finset.prod_inv_distrib]
        field_simp
      · simp
    · intro s hs
      have hs' : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
          s * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ chartRingOver S y c := by
        intro c hc
        exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hs c) hc
      have hlift : ∀ I : Cell K ι 0, Good y I.1 → ∃ w ∈ locPart ι (quotPart S (mIdealOver S y)) (cellMon S I.1) n,
          evMap y I.1 w = s := fun I hI =>
        exists_lift hI (fun k => Finset.min'_mem _ (I.2.1 k)) n
          (hs' _ fun k => hI k _ (Finset.min'_mem _ (I.2.1 k)))
      classical
      let z : CechC S ι (MRingOver S ι ⧸ mIdealOver S y) 0 := fun I =>
        if hI : Good y I.1 then (hlift I hI).choose else 0
      have hzC : ∀ I : Cell K ι 0, z I ∈ locPart ι (quotPart S (mIdealOver S y)) (cellMon S I.1) n := by
        intro I
        by_cases hI : Good y I.1
        · simp only [z, dif_pos hI]; exact (hlift I hI).choose_spec.1
        · simp only [z, dif_neg hI]; exact Submodule.zero_mem _
      have hzv : ∀ I : Cell K ι 0, Good y I.1 → evMap y I.1 (z I) = s := by
        intro I hI
        simp only [z, dif_pos hI]
        exact (hlift I hI).choose_spec.2
      have hzCc : z ∈ cechCc ι (quotPart S (mIdealOver S y)) n 0 :=
        Submodule.mem_pi.mpr fun I _ => hzC I
      have hzD : cechD S ι _ 0 z = 0 := by
        funext J
        by_cases hJ : Good y J.1
        · refine evMap_injOn y hJ n (cechD_mem_locPart n 0 hzCc J) (Submodule.zero_mem _) ?_
          have hconst : constD K ι Ω 0 (fun I => evMap y I.1 (z I)) J = constD K ι Ω 0 (fun _ => s) J :=
            CechPointVanish.constD_congr J.1 0 (fun I hIJ => hzv I fun k i hi => hJ k i (hIJ k hi)) J
              fun k => subset_refl _
          rw [evMap_cechD z J hJ, hconst, constD_const, Pi.zero_apply, map_zero]
        · unfold Good at hJ
          push Not at hJ
          obtain ⟨k, i, hi, hy0⟩ := hJ
          have := subsingleton_of_bad (S := S) hi hy0
          exact @Subsingleton.elim _ this _ _
      refine ⟨⟨z, Submodule.mem_inf.mpr ⟨hzCc, hzD⟩⟩, ?_⟩
      rw [hφ]
      exact hzv (cell0 c₀) hg₀
  · intro z d g _ _ hz1
    rw [hφ, hz1 (cell0 c₀), evMap_mk y hg₀]
    simp
end HZeroRowPlaceData
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
