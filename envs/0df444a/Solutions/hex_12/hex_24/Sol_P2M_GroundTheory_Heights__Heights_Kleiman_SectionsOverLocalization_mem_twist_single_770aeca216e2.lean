-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_twist_single_770aeca216e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:44.908239+00:00
-- url     : https://prove2.me/submissions/02fbf17f-4f44-4d15-b333-6b5b8fce83e7

import Mathlib
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Hyps
import Definitions.hex_e2.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
import Definitions.hex_cd.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
import Definitions.hex_35.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsAlt
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Theorems.hex_7a.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_zpow_ratio_mem_overRing_506985d046c5
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_57.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_latOf_b90cdaf55fed
import Theorems.hex_e2.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f
import Theorems.hex_a7.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_mem_twist_twistSys_iff_89a1717ba8b8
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver cechZc quotPart cechMap)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomogIdeal)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (β : K → ℤ) (c : ℤ) {i : Fin (N + 1)}
    (hi : baseVec y k₀ e i ≠ 0) (t : Ω) :
    t ∈ ((TranslateEq.ofSecond (bundleOfDeg (e := e) hy β)).twist (Kleiman.twistSys S (baseVec y k₀ e) c)).sub
        (Kleiman.singleChart hi) ↔
      ∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) →
        t * genInv y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d ∈ overRing (S := S) y k₀ e d i := by
  rw [TranslateEq.mem_twist_twistSys_iff (TranslateEq.ofSecond (bundleOfDeg (e := e) hy β)).toSubSystem c
    (Kleiman.singleChart hi) (Finset.mem_singleton_self i)]
  constructor
  · rintro ⟨u, hu, rfl⟩ d hd
    have hu' : u ∈ latOf (S := S) y k₀ e β i := (ofSecond_sub_single (bundleOfDeg (e := e) hy β) hi u).1 hu
    have h1 := (mem_latOf β i u).1 hu' d hd
    rw [genInv_add_baseDeg β c hd]
    have heq : baseVec y k₀ e i ^ c • u * (genInv y β d * y ⟨k₀, d k₀⟩ ^ (-c)) =
        (y ⟨k₀, d k₀⟩ / baseVec y k₀ e i) ^ (-c) * (u * genInv y β d) := by
      have ha : baseVec y k₀ e i ^ c ≠ 0 := zpow_ne_zero c hi
      have hb : y ⟨k₀, d k₀⟩ ^ c ≠ 0 := zpow_ne_zero c (hd k₀)
      rw [smul_eq_mul, div_zpow]
      simp only [zpow_neg]
      field_simp
    rw [heq]
    exact mul_mem (zpow_ratio_mem_overRing d i (-c)) h1
  · intro h
    refine ⟨baseVec y k₀ e i ^ (-c) * t, ?_, ?_⟩
    · refine (ofSecond_sub_single (bundleOfDeg (e := e) hy β) hi _).2 ((mem_latOf β i _).2 fun d hd => ?_)
      have h1 := h d hd
      rw [genInv_add_baseDeg β c hd] at h1
      have heq : baseVec y k₀ e i ^ (-c) * t * genInv y β d =
          (y ⟨k₀, d k₀⟩ / baseVec y k₀ e i) ^ c * (t * (genInv y β d * y ⟨k₀, d k₀⟩ ^ (-c))) := by
        have ha : baseVec y k₀ e i ^ c ≠ 0 := zpow_ne_zero c hi
        have hb : y ⟨k₀, d k₀⟩ ^ c ≠ 0 := zpow_ne_zero c (hd k₀)
        rw [div_zpow, zpow_neg, zpow_neg]
        field_simp
      rw [heq]
      exact mul_mem (zpow_ratio_mem_overRing d i c) h1
    · rw [smul_eq_mul, ← mul_assoc, ← zpow_add₀ hi, add_neg_cancel, zpow_zero, one_mul]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
