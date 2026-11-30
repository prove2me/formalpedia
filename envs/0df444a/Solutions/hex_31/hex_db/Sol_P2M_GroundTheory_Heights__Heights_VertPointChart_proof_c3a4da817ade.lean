-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VertPointChart_proof_c3a4da817ade
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:46:14.313667+00:00
-- url     : https://prove2.me/submissions/7c3ec94d-b872-48da-ae9c-42c5b6aa7609

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
import Theorems.hex_55.hex_54.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_aeval_eq_37f2fe7c4869
import Theorems.hex_b0.hex_46.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_X_pow_mul_9b8d9390e169
import Theorems.hex_a3.hex_af.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_chartPrimeB_710d15333908
import Theorems.hex_07.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_curvePtIdeal_eq_e82b01b38085
import Theorems.hex_ce.hex_92.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_chartPrimeB_isMaximal_55c2a7ed2e6f
import Theorems.hex_72.hex_84.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_locSub_570f2eb4439c
import Theorems.hex_ad.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_chart_le_locSub_a6de5b06fc05
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_59.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_aeval_mul_zpow_mem_8dee188c49b4
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_3d.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_X_mem_mCoordIdeal_b9f048888b0a
import Theorems.hex_5e.hex_38.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_full_34f05d497a92
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open VerticalPointChart
namespace GroundTheory.Heights₂.Heights
namespace VertPointChart
theorem _root_.solution (hC : CurveCharts.Statement) : VertPointChart.Statement := by
  intro T _ K' _ _ y s hy hs hsP W hW t ht
  have hWp : W.IsPrime := hW.1.1.1
  have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hW.1.1.2
  have hyt : y ⟨(), t⟩ ≠ 0 := fun h0 =>
    ht (hPW (HilbertSamuel.SmallSectionsNonzero.X_mem_mCoordIdeal y _ h0))

  have hv := IndefiniteRowSideFullHecke.HeightsSet.CurveDivVertical.full Unit (fun _ => T) (mCoordIdeal y) s (fun _ => 1) hy hs hsP W hW
  rw [IsHorizontal, ← Ne, Submodule.ne_bot_iff] at hv
  obtain ⟨n, hn, hn0⟩ := hv
  have hCB := hC T K' y hy
  have hmax := chartPrimeB_isMaximal y hCB.1 hPW hWp ht hyt hn0 (Ideal.mem_comap.mp hn)
  rw [curvePtIdeal_eq y hPW hWp ht hyt]
  have hmp : (chartPrimeB y t W hyt).IsPrime := hmax.isPrime

  have hrat : ∀ u : T, y ⟨(), u⟩ / y ⟨(), t⟩ ∈ locSub y _ hmp := by
    obtain ⟨t', hyt', h'⟩ := hCB.2.2 _ hmax
    have hinv : y ⟨(), t'⟩ / y ⟨(), t⟩ ∈ locSub y _ hmp := by
      obtain ⟨a, b, hb, hab⟩ := h' t
      have hab' : (a : K') * y ⟨(), t'⟩ = b * y ⟨(), t⟩ := by
        rw [← hab]
        field_simp
      refine mem_locSub.mpr ⟨b, a, ?_, ?_⟩
      · intro ha
        obtain ⟨d, g, hg, hgW, hd⟩ := mem_chartPrimeB.mp ha
        obtain ⟨e, k, hk, hbk⟩ := exists_rep y hyt (mem_chart y hyt b)
        apply hb
        refine mem_chartPrimeB.mpr ⟨e, k, hk, ?_, hbk⟩
        apply mem_of_X_pow_mul hWp ht (n := d + 1)
        refine mem_of_aeval_eq y hPW (form_mul (form_mul hg (form_X t')) (form_X_pow t e))
          (form_mul (form_X_pow t (d + 1)) hk) (by omega) ?_ (W.mul_mem_right _ (W.mul_mem_right _ hgW))
        simp only [map_mul, map_pow, aeval_X]
        linear_combination (-(y ⟨(), t'⟩ * y ⟨(), t⟩ ^ e)) * hd + (y ⟨(), t⟩ ^ (d + 1)) * hbk +
          (y ⟨(), t⟩ ^ d * y ⟨(), t⟩ ^ e) * hab'
      · rw [← hab]
        field_simp
    intro u
    obtain ⟨a, b, hb, hab⟩ := h' u
    have hu : y ⟨(), u⟩ / y ⟨(), t'⟩ ∈ locSub y _ hmp := mem_locSub.mpr ⟨a, b, hb, hab⟩
    have hprod := mul_mem hu hinv
    have he : y ⟨(), u⟩ / y ⟨(), t'⟩ * (y ⟨(), t'⟩ / y ⟨(), t⟩) = y ⟨(), u⟩ / y ⟨(), t⟩ := by
      field_simp
    rwa [he] at hprod
  refine ⟨hmax, fun u => mem_locSub.mp (hrat u), fun d g hg => ⟨fun hgW => ?_, ?_⟩⟩
  · have hr : aeval y g * y ⟨(), t⟩ ^ (-(d : ℤ)) ∈ chartRingZ y (fun _ => t) :=
      HilbertSamuel.NormCountBounded.aeval_mul_zpow_mem y t hg
    obtain ⟨a, b, hb, hab⟩ := mem_locSub.mp (chart_le_locSub y _ hmp t hrat hr)
    rw [zpow_neg, zpow_natCast] at hab
    have hab' : (b : K') * aeval y g = a * y ⟨(), t⟩ ^ d := by
      rw [← hab]
      field_simp
    refine ⟨a, b, ?_, hb, hab'⟩
    obtain ⟨e, k, hk, hbk⟩ := exists_rep y hyt (mem_chart y hyt b)
    refine mem_chartPrimeB.mpr ⟨e + d, k * g, form_mul hk hg, W.mul_mem_left _ hgW, ?_⟩
    rw [map_mul]
    linear_combination (-(y ⟨(), t⟩ ^ e)) * hab' + (aeval y g) * hbk
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨e, w, hw, hwW, hae⟩ := mem_chartPrimeB.mp ha
    obtain ⟨f, k, hk, hbk⟩ := exists_rep y hyt (mem_chart y hyt b)
    have hkW : k ∉ W := fun hkW => hb (mem_chartPrimeB.mpr ⟨f, k, hk, hkW, hbk⟩)
    have h1 : X ⟨(), t⟩ ^ e * (k * g) ∈ W :=
      mem_of_aeval_eq y hPW (form_mul (form_X_pow t (d + f)) hw) (form_mul (form_X_pow t e) (form_mul hk hg))
        (by omega) (by
          simp only [map_mul, map_pow, aeval_X]
          linear_combination (-(y ⟨(), t⟩ ^ (d + f))) * hae + (y ⟨(), t⟩ ^ e * aeval y g) * hbk -
            (y ⟨(), t⟩ ^ e * y ⟨(), t⟩ ^ f) * hab)
        (W.mul_mem_left _ hwW)
    exact (hWp.mem_or_mem (mem_of_X_pow_mul hWp ht h1)).resolve_left hkW
end VertPointChart
end GroundTheory.Heights₂.Heights
