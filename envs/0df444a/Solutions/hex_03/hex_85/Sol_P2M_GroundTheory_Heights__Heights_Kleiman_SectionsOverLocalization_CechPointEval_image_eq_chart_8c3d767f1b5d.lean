-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_image_eq_chart_8c3d767f1b5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:53.981054+00:00
-- url     : https://prove2.me/submissions/855004a3-c298-4d6b-8c69-9be833f364ad

import Mathlib
import Definitions.hex_dd.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisMore
import Definitions.hex_56.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPart
import Definitions.hex_8b.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsOfMemChartRing
import Theorems.hex_00.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_prod_X_mem_3e5cedb6aa70
import Theorems.hex_e1.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_aeval_prod_X_a90d6611b7e3
import Theorems.hex_63.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_prod_pow_add_21231a602aaa
import Theorems.hex_fc.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_aeval_div_mem_chartRing_a8a4532c6a9c
import Theorems.hex_c3.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_of_mem_chartRing_6f19e6b1b86d
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_94.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_evMap_mk_02c2d282a1ae
import Theorems.hex_37.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_rep_84bbc8ee05b1
import Theorems.hex_79.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_isMultiHomog_mul_7f0dd31f716c
import Theorems.hex_cb.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_isMultiHomog_prod_X_80b288a3bfc1
import Theorems.hex_bb.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cellMon_mono_08e22b756e32
import Theorems.hex_58.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cellRes_mem_locPart_a925ffa83428
import Theorems.hex_cd.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cellRes_mk_6940d92b46b7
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cellMon cellRes locPart mIdealOver mConeMapOver chartRingOver quotPart)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointEval
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointEval
theorem _root_.solution (hfield : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → IsField (chartRingOver F y c))
    {I : ∀ k, Finset (ι k)} (hI : Good y I) {c : ∀ k, ι k} (hcI : ∀ k, c k ∈ I k) (β : K → ℤ) :
    (locPart ι (quotPart F (mIdealOver F y)) (cellMon F I) β).map (evMap y I) =
      (locPart ι (quotPart F (mIdealOver F y)) (cellMon F (chart c)) β).map (evMap y (chart c)) := by
  classical
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => hI k (c k) (hcI k)
  have hcg : Good y (chart c) := fun k i hi => by rw [Finset.mem_singleton.mp hi]; exact hc k
  have hsub : ∀ k, chart c k ⊆ I k := fun k => Finset.singleton_subset_iff.mpr (hcI k)
  have hP : ∀ b : K → ℕ, ∏ k, y ⟨k, c k⟩ ^ b k ≠ 0 :=
    fun b => Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  have hres : ∀ x, evMap y I (cellRes F _ (chart c) I x) = evMap y (chart c) x := by
    intro x
    induction x using LocalizedModule.induction_on with
    | h m t =>
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [CechPointVanish.cellRes_mk (CechPointVanish.cellMon_mono hsub), evMap_mk y hI, evMap_mk y hcg]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, t, a, ht, hg, hd, rfl⟩ := exists_rep hx
    rcases hd with hd | rfl
    swap
    · rw [map_zero, LocalizedModule.zero_mk, map_zero]
      exact Submodule.zero_mem _
    have ht0 := aeval_ne_zero_of_mem hI t.2
    have hu := aeval_div_mem_chartRing y c ht
    have hu0 : (⟨_, hu⟩ : chartRingOver F y c) ≠ 0 :=
      fun h => div_ne_zero ht0 (hP a) (congrArg Subtype.val h)
    obtain ⟨v, hv⟩ := (hfield c hc).mul_inv_cancel hu0
    obtain ⟨b, h, hh, hvh⟩ := exists_of_mem_chartRing y c hc v.2
    have hprod : aeval y (t : MRingOver F ι) * aeval y h =
        (∏ k, y ⟨k, c k⟩ ^ a k) * ∏ k, y ⟨k, c k⟩ ^ b k := by
      have e := congrArg Subtype.val hv
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at e
      rw [hvh] at e
      field_simp [hP a, hP b] at e
      linear_combination e
    have hh0 : aeval y h ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      exact mul_ne_zero (hP a) (hP b) hprod.symm
    refine ⟨LocalizedModule.mk (Ideal.Quotient.mk _ (g * h)) ⟨_, prod_X_mem c (a + b)⟩, ?_, ?_⟩
    · refine Submodule.subset_span ⟨_, ⟨_, prod_X_mem c (a + b)⟩, a + b, isMultiHomog_prod_X c (a + b),
        Submodule.subset_span ⟨g * h, ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · intro k
        have := hd k
        simp only [Pi.add_apply, Nat.cast_add]
        omega
      · have e : (fun k => ((β + fun k => ((a + b) k : ℤ)) k).toNat) = (fun k => (β k + a k).toNat) + b := by
          funext k
          have := hd k
          simp only [Pi.add_apply, Nat.cast_add]
          omega
        rw [e]
        exact isMultiHomog_mul hg hh
    · rw [evMap_mk y hcg, evMap_mk y hI, map_mul, aeval_prod_X, prod_pow_add, ← hprod]
      exact mul_div_mul_right _ _ hh0
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨cellRes F _ (chart c) I x,
      CechPointVanish.cellRes_mem_locPart (CechPointVanish.cellMon_mono hsub) β hx, hres x⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointEval
