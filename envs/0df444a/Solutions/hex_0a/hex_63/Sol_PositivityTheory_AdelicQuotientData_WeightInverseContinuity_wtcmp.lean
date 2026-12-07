-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightInverseContinuity.wtcmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:20.198114+00:00
-- url     : https://prove2.me/submissions/6c06297e-960a-46b7-809b-f371cdbf46a5

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
import Theorems.hex_37.hex_c3.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_invL_one
import Theorems.hex_51.hex_fe.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_continuousAt_invL
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.WeightInverseContinuity
theorem _root_.solution (hH0 : H0) (hK1 : K1) (hk : 1 ≤ a) (M : ℕ) : ∃ r0 > 0, ∃ Bw : ℝ, 0 ≤ Bw ∧
    ∀ (F : GA E a → ℂ) (C : ℝ), 0 ≤ C → (∀ h, ‖F h‖ ≤ C * wt M h) →
      ∀ g, ∀ x ∈ Metric.ball (oneL E a) r0, ‖chart F g x‖ ≤ C * Bw * wt M g := by
  set Q : ℝ := ‖oneL E a‖ + 1 with hQdef
  have ev1 : ∀ᶠ z in 𝓝 (oneL E a), z ∈ invSet E a := isOpen_invSet.mem_nhds isUnit_one
  have ev2 : ∀ᶠ z in 𝓝 (oneL E a), ‖invL z‖ < Q :=
    continuousAt_invL.norm.eventually (Iio_mem_nhds (by show ‖invL (oneL E a)‖ < Q; rw [invL_one]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  obtain ⟨B, N, hB, hP⟩ := (hH0 E a).2.2.2.2.2.1
  have hht := (hH0 E a).1
  have hpos := (hK1 E a hk).2.1
  have hle := (hK1 E a hk).2.2.1
  set P : ℝ := max (B * (1 + Q + (‖oneL E a‖ + r)) ^ N) 1 with hPdef
  have hP1 : 1 ≤ P := le_max_right _ _
  refine ⟨r, hr, P ^ M, by positivity, fun F C hC hF g x hx => ?_⟩
  obtain ⟨hxu, hxQ⟩ := hball x hx
  have hxu' : IsUnit (Matrix.of x) := hxu
  rw [chart, dif_pos hxu']
  set u := hxu'.unit with hu
  have e1 : (Matrix.of.symm (u⁻¹).val : LieI (InfinitePlace E) a) = invL x := by
    rw [Matrix.coe_units_inv, hu, IsUnit.unit_spec]; rfl
  have e2 : (Matrix.of.symm u.val : LieI (InfinitePlace E) a) = x := by
    rw [hu, IsUnit.unit_spec]; rfl
  have hx1 : ‖x‖ ≤ ‖oneL E a‖ + r := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hd : dmin (g * infGL E a u) ≤ P * dmin g := by
    have hP0 : 0 < P := by linarith
    have : dmin (g * infGL E a u) / P ≤ dmin g := by
      have : Nonempty {ξ : Fin a → E // ξ ≠ 0} :=
        ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hk⟩)⟩⟩
      refine le_ciInf fun ξ => ?_
      rw [div_le_iff₀ hP0]
      have h1 := hle (g * infGL E a u) ξ.1 ξ.2
      have h2 := hP u⁻¹ (g * infGL E a u) ξ.1 ξ.2
      rw [mul_assoc g, ← map_mul, mul_inv_cancel, map_one, mul_one, inv_inv, e1, e2] at h2
      have h3 := hht g ξ.1 ξ.2
      have h4 : (1 + ‖invL x‖ + ‖x‖) ^ N ≤ (1 + Q + (‖oneL E a‖ + r)) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith) N
      calc dmin (g * infGL E a u) ≤ ht (g * infGL E a u) ξ.1 := h1
        _ ≤ B * (1 + ‖invL x‖ + ‖x‖) ^ N * ht g ξ.1 := h2
        _ ≤ B * (1 + Q + (‖oneL E a‖ + r)) ^ N * ht g ξ.1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hB) h3.le
        _ ≤ P * ht g ξ.1 := mul_le_mul_of_nonneg_right (le_max_left _ _) h3.le
        _ = ht g ξ.1 * P := mul_comm _ _
    rwa [div_le_iff₀ hP0, mul_comm] at this
  have hw : wt M (g * infGL E a u) ≤ P ^ M * wt M g := by
    unfold wt
    rw [← mul_pow]
    refine pow_le_pow_left₀ (le_min zero_le_one (hpos _).le) ?_ M
    rw [mul_min_of_nonneg _ _ (by linarith), mul_one]
    exact le_min ((min_le_left _ _).trans hP1) ((min_le_right _ _).trans hd)
  calc _ ≤ C * wt M (g * infGL E a u) := hF _
    _ ≤ C * (P ^ M * wt M g) := mul_le_mul_of_nonneg_left hw hC
    _ = _ := by ring
end PositivityTheory.AdelicQuotientData.WeightInverseContinuity
