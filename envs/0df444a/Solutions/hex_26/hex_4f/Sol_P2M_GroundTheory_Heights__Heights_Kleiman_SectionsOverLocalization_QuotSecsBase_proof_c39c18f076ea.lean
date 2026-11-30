-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_QuotSecsBase_proof_c39c18f076ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:45:21.187295+00:00
-- url     : https://prove2.me/submissions/71be0306-6cfe-4e42-b901-8f4dbef0cc8b

import Mathlib
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Hyps
import Definitions.hex_e2.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
import Definitions.hex_cd.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
import Definitions.hex_35.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsAlt
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Theorems.hex_be.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_le_f0d248c16ec7
import Theorems.hex_12.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_twist_single_770aeca216e2
import Theorems.hex_78.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_ideal_single_421cbc77e26b
import Theorems.hex_fc.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_le_chart_3aa0859b2d0f
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_9c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homogeneousComponent_mem_satIdeal_cd4cc1da76e1
import Theorems.hex_3f.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_self_099277069d2f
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace QuotSecsBase
theorem _root_.solution (hV : QuotCocycleValues.Statement) (hL : QuotChartLift.Statement)
    (hI : QuotIdealSub.Statement) : QuotSecsBase.Statement := by
  intro S _ _ K _ _ ι _ _ Ω _ _ y k₀ N e J hJ hy _ β
  set x := baseVec y k₀ e with hx
  refine ⟨TranslateEq.ofSecond (bundleOfDeg (e := e) hy β), satIdeal S y k₀ e J,
    fun p hp n => homogeneousComponent_mem_satIdeal hp n, fun c z'' hz'' => ?_⟩
  have hγ : β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀ = β + (c : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀ := by
    rw [natCast_zsmul]
  rw [hγ] at hz'' ⊢
  set γ := β + (c : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀ with hγdef
  obtain ⟨w, hwa, hwb, hwc⟩ := hV S K ι Ω y J hJ γ z'' hz''
  have hlift := hL S K ι Ω y k₀ N e J γ w hy hwa hwb
  choose sf hsf using hlift
  have hpick : ∀ I : Kleiman.Chart x, ∃ i, i ∈ I.1 := fun I => I.2.1
  choose pick hpick using hpick
  have hxp : ∀ I : Kleiman.Chart x, x (pick I) ≠ 0 := fun I => (Kleiman.mem_support x).1 (I.2.2 (hpick I))
  have hsingle : ∀ {i} (hi : x i ≠ 0), pick (Kleiman.singleChart hi) = i := fun {i} hi => by
    simpa [Kleiman.singleChart] using hpick (Kleiman.singleChart hi)
  refine ⟨fun I => sf (pick I) (hxp I), fun I => ?_, fun I₁ I₂ h12 => ?_, fun t ht htI => ?_⟩
  ·
    have h1 := (mem_twist_single (S := S) hy β (c : ℤ) (hxp I) _).2 fun d hd => (hsf _ (hxp I) d hd).1
    refine SubSystem.mono _ (Kleiman.singleChart (hxp I)) I ?_ _ h1
    exact Finset.singleton_subset_iff.2 (hpick I)
  ·
    refine hI S K ι Ω y k₀ N e J hy β (c : ℤ) I₂ _ fun d hd => ?_
    have h1 := (hsf _ (hxp I₁) d hd).2
    have h2 := (hsf _ (hxp I₂) d hd).2
    have h1' := mem_span_of_le (overRing_le_chart d I₂ (h12 (hpick I₁))) h1
    have h2' := mem_span_of_le (overRing_le_chart d I₂ (hpick I₂)) h2
    have := sub_mem h1' h2'
    rw [← sub_mul, sub_sub_sub_cancel_right] at this
    exact this
  ·
    refine hwc t ?_ fun d hd => ?_
    ·
      simp only [secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
        Subalgebra.mem_toSubmodule]
      intro d hd
      have hi : x (e (d k₀)) ≠ 0 := by simpa [hx, IndefiniteRowSideFullHecke.Kleiman2.blockVec] using hd k₀
      have h1 := (mem_twist_single (S := S) hy β (c : ℤ) hi t).1
        ((Submodule.mem_iInf _).1 ht (Kleiman.singleChart hi)) d hd
      rw [overRing_self] at h1
      exact h1
    · have hi : x (e (d k₀)) ≠ 0 := by simpa [hx, IndefiniteRowSideFullHecke.Kleiman2.blockVec] using hd k₀
      have h1 := mem_ideal_single hy β (c : ℤ) hi (htI (Kleiman.singleChart hi)) hd
      have key : ∀ j (hj : x j ≠ 0), j = e (d k₀) → (sf j hj - w d) * genInv y γ d ∈
          Submodule.span (overRing (S := S) y k₀ e d (e (d k₀))) (dehom S y J d) := by
        intro j hj hj'
        subst hj'
        exact (hsf _ hj d hd).2
      have h2 := key _ (hxp (Kleiman.singleChart hi)) (hsingle hi)
      have h3 := add_mem h1 h2
      rw [← add_mul, sub_add_sub_cancel, overRing_self] at h3
      exact h3
end QuotSecsBase
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
