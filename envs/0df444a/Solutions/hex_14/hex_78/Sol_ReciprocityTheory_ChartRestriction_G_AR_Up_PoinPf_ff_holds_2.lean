-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf.ff_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:48:22.858658+00:00
-- url     : https://prove2.me/submissions/7c6859ac-4353-4c67-8ae8-3ada2daad4da

import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_53.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPf
import Definitions.hex_bc.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfG
import Theorems.hex_ef.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaSum
import Theorems.hex_f2.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cs_sq
import Theorems.hex_d4.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_meas_kaY
import Theorems.hex_0d.hex_f6.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_lact_rmul__89f1ed0b782e
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_24.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_bchar_ne
import Theorems.hex_ea.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cpt_cont
import Theorems.hex_98.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_cont
import Theorems.hex_d2.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_mem_dom_iff
import Theorems.hex_cd.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lunfold
import Theorems.hex_99.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_meas_indC
import Theorems.hex_9d.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_bchar_ne
import Theorems.hex_40.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_enorm_poin_le
import Theorems.hex_d5.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_cpt
import Theorems.hex_65.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_pos
import Theorems.hex_35.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_kaY_rmul
import Theorems.hex_0c.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_rmulDom
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
theorem _root_.solution : FFStatement (E := E) := by
  intro r X x0 la W bb F P H FF hFF
  obtain ⟨hx0, hPD, hW, -, hbb, -, hA, hP, hPF⟩ := H
  classical
  obtain ⟨D⟩ := ExtFPf.luData_of lu_holds X x0 hx0
  have hs : 2 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb := by
    have : 0 ≤ 2 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨C1, hC1, hsum⟩ := kaSum X hx0 hPD hs
  have hsumY : ∀ y ∈ X.dom, ∑' γ : X.Γ, ENNReal.ofReal (kaY X x0 bb (lact γ.1 y)) ≤ C1 := by
    intro y hy
    have hb := FrameDegreeData.bOf_mem X hy
    have ho : IsOrth X (rmul y (FrameDegreeData.bOf X y)) := FrameDegreeData.ortho_bOf X hy
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) (hsum _ ho)
    rw [lact_rmul' γ.1 y (FrameDegreeData.bOf X y),
      kaY_rmul X hx0 ((PairUnfoldPf.lact_mem_dom_iff X γ.2 y).2 hy) hb]
  set Pd := X.dom.indicator P with hPd
  have hPdm : Measurable Pd := PairUnfoldPf.meas_indC X hP.1.continuousOn
  set ψ : Frame X.Ψ r → ℝ≥0∞ := fun y => ‖Pd y‖ₑ ^ 2 * W y / ENNReal.ofReal (kaY X x0 bb y) with hψ
  have hψm : Measurable ψ :=
    ((hPdm.enorm.pow_const 2).mul hW.1).div (meas_kaY X x0 bb).ennreal_ofReal
  have hψB : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul y b) = ψ y := by
    intro y hy b hb
    have hyb : rmul y b ∈ X.dom := rmulDom X hb hy
    simp only [hψ, hPd, Set.indicator_of_mem hyb, Set.indicator_of_mem hy, hP.2 y hy b hb,
      hW.2.1 y hy b hb, kaY_rmul X hx0 hy hb]
    have hpos : 0 < ‖bchar la b‖ ^ 2 := pow_pos (norm_pos_iff.2 (bchar_ne X la hb)) 2
    have h0 : ENNReal.ofReal (‖bchar la b‖ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
    have ht : ENNReal.ofReal (‖bchar la b‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc : ‖bchar la b‖ₑ ^ 2 = ENNReal.ofReal (‖bchar la b‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [enorm_mul, mul_pow, hc]
    congr 1
    rw [ENNReal.div_eq_inv_mul]
    calc ENNReal.ofReal (‖bchar la b‖ ^ 2) * ‖P y‖ₑ ^ 2 * ((ENNReal.ofReal (‖bchar la b‖ ^ 2))⁻¹ * W y)
        = (ENNReal.ofReal (‖bchar la b‖ ^ 2) * (ENNReal.ofReal (‖bchar la b‖ ^ 2))⁻¹) *
            (‖P y‖ₑ ^ 2 * W y) := by ring
      _ = ‖P y‖ₑ ^ 2 * W y := by rw [ENNReal.mul_inv_cancel h0 ht, one_mul]
  have hpt : ∀ z ∈ FF, ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z) ≤
      C1 * ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) := by
    intro z hz
    have hy : cpt X x0 z ∈ X.dom := hFF.2.1 hz
    have hk0 : ∀ γ : X.Γ, ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z))) ≠ 0 := fun γ =>
      (ENNReal.ofReal_pos.2 (kaY_pos _ _ _ _)).ne'
    have hkt : ∀ γ : X.Γ, ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z))) ≠ ⊤ := fun _ =>
      ENNReal.ofReal_ne_top
    have hcs := cs_sq (fun γ : X.Γ => ‖P (lact γ.1 (cpt X x0 z))‖ₑ)
      (fun γ => ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z)))) hk0 hkt
    have h1 : ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) ≤
        (∑' γ : X.Γ, ‖P (lact γ.1 (cpt X x0 z))‖ₑ) ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
      exact pow_le_pow_left₀ zero_le (enorm_poin_le X la P _) 2
    have h2 : ∀ γ : X.Γ, ‖P (lact γ.1 (cpt X x0 z))‖ₑ ^ 2 /
        ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z))) * W (cpt X x0 z) =
          ψ (lact γ.1 (cpt X x0 z)) := by
      intro γ
      have hγy : lact γ.1 (cpt X x0 z) ∈ X.dom := (PairUnfoldPf.lact_mem_dom_iff X γ.2 _).2 hy
      simp only [hψ, hPd, Set.indicator_of_mem hγy, hW.2.2 γ.1 γ.2 _ hy]
      rw [ENNReal.mul_div_right_comm]
    calc ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z)
        ≤ ((∑' γ : X.Γ, ‖P (lact γ.1 (cpt X x0 z))‖ₑ ^ 2 /
            ENNReal.ofReal (kaY X x0 bb (lact γ.1 (cpt X x0 z)))) * C1) * W (cpt X x0 z) :=
          mul_le_mul_of_nonneg_right
            (h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (hsumY _ hy) zero_le))) zero_le
      _ = C1 * ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) := by
          rw [← tsum_congr h2, ENNReal.tsum_mul_right]; ring
  have hmeasγ : ∀ γ : X.Γ, AEMeasurable (fun z => ψ (lact γ.1 (cpt X x0 z)))
      ((muF X x0).restrict FF) := fun γ =>
    (hψm.comp ((PairUnfoldPf.lact_cont X γ.1).comp (PairUnfoldPf.cpt_cont X x0)).measurable).aemeasurable
  have hunf := PairUnfoldPf.lunfold D FF measInv_holds hx0 hFF ψ hψm hψB
  have hrhs : ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 =
      ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * W (cpt X x0 z) ∂muF X x0 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ExtFPf.ae_OmF] with z hz
    have hyd : cpt X x0 z ∈ X.dom := hz
    simp only [hψ, hPd, Set.indicator_of_mem hyd, hPF z hz, kaY_cpt X hx0]
    rw [ENNReal.ofReal_div_of_pos (by unfold kaF; exact Real.exp_pos _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ENNReal.mul_div_right_comm]
  unfold InFF
  calc ∫⁻ z in FF, ENNReal.ofReal (‖poin X la P (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z) ∂muF X x0
      ≤ ∫⁻ z in FF, C1 * ∑' γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0 := setLIntegral_mono' hFF.1 hpt
    _ = C1 * ∑' γ : X.Γ, ∫⁻ z in FF, ψ (lact γ.1 (cpt X x0 z)) ∂muF X x0 := by
        rw [lintegral_const_mul' _ _ hC1.ne, lintegral_tsum hmeasγ]
    _ = C1 * ∫⁻ z, ψ (cpt X x0 z) ∂muF X x0 := by rw [hunf]
    _ < ⊤ := ENNReal.mul_lt_top hC1 (by rw [hrhs]; exact hA)
end ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
