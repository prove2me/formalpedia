-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.horm_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:35.521572+00:00
-- url     : https://prove2.me/submissions/43569ede-0a78-4905-803a-a05d4fd27a4e

import Definitions.hex_7f.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfA
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Theorems.hex_39.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_isOpen_nonvanishingLocus
import Theorems.hex_3f.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_setLIntegral_muF
import Theorems.hex_96.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_dbar_ka
import Theorems.hex_00.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_ofReal_mul_ofReal_nonneg
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_exp_ph
import Theorems.hex_96.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoA_horm_open
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_52.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_ka_contDiffAt
import Theorems.hex_81.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_levi_rh_nonneg
import Theorems.hex_ee.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_logDens_contDiffAt
import Theorems.hex_bf.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_rhF_contDiffAt
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
import Theorems.hex_64.hex_1e.Thm_ReciprocityTheory_L2DbarEstimates_contDiffOn_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoA ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
theorem _root_.solution (hExG : ExhaustGStatement (E := E)) (hGrad : RhGradFStatement (E := E)) (hx0 : IsOrth X x0)
    {W : Frame X.Ψ r → ℝ≥0∞} {Ps : Frame X.Ψ r → ℝ} {g1 : V (nd X) → ℂ} {bb m : ℝ} (hbb : 0 < bb)
    (hm : bb ^ 2 * ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) + bb < m)
    (hg1 : DifferentiableOn ℂ g1 (OmF X x0))
    (hPs : ContDiffOn ℝ ∞ (fun z => Ps (cpt X x0 z)) {z | z ∈ OmF X x0 ∧ g1 z ≠ 0})
    (hWPs : ∀ z, z ∈ OmF X x0 → g1 z ≠ 0 →
      W (cpt X x0 z) = ENNReal.ofReal (Real.exp (-Ps (cpt X x0 z))))
    (hLev : ∀ z, z ∈ OmF X x0 → g1 z ≠ 0 → ∀ ξ : Fin (nd X) → ℂ,
      m * (leviV (nd X) (fun w => ((rhF X x0 w : ℝ) : ℂ)) z ξ).re ≤
        (leviV (nd X) (fun w => ((Ps (cpt X x0 w) - Real.log (densF X x0 w) : ℝ) : ℂ)) z ξ).re)
    {f0 : Frame X.Ψ r → ℂ} (hf0 : DifferentiableOn ℂ f0 X.dom) :
    ∃ F' : V (nd X) → ℂ, DifferentiableOn ℂ F' (Om1 X x0 g1) ∧
      ∫⁻ z in Om1 X x0 g1, ENNReal.ofReal (‖(kaF X x0 bb z : ℂ) * f0 (cpt X x0 z) - F' z‖ ^ 2 /
          kaF X x0 bb z) * W (cpt X x0 z) ∂muF X x0 ≤
        ENNReal.ofReal (bb ^ 2 * ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) / (m - bb)) *
          ∫⁻ z in Om1 X x0 g1, ENNReal.ofReal (kaF X x0 bb z * ‖f0 (cpt X x0 z)‖ ^ 2) *
            W (cpt X x0 z) ∂muF X x0 := by
  set C : ℝ := ((X.Ψ.card * min X.p0 (r - X.p0) : ℕ) : ℝ) with hCdef
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hmb : 0 < m - bb := by nlinarith [mul_nonneg (sq_nonneg bb) hC0]
  set q : ℝ := bb ^ 2 * C / (m - bb) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (sq_nonneg _) hC0) hmb.le
  have key : q * (m - bb) = bb ^ 2 * C := by rw [hqdef]; field_simp
  have hU := isOpen_nonvanishingLocus X x0 hg1
  obtain ⟨S, hSz, -⟩ := hExG r X x0 hx0 g1 hg1
  have hsubU : Om1 X x0 g1 ⊆ OmF X x0 := fun z hz => hz.1
  set PL : V (nd X) → ℝ := fun z => Ps (cpt X x0 z) - Real.log (densF X x0 z) with hPL
  set ph : V (nd X) → ℝ := fun z => PL z + (-bb) * rhF X x0 z with hph_def
  set F0 : V (nd X) → ℂ := fun z => (kaF X x0 bb z : ℂ) * f0 (cpt X x0 z) with hF0_def
  set hr : V (nd X) → ℝ := fun z => q * (kaF X x0 bb z ^ 2 * ‖f0 (cpt X x0 z)‖ ^ 2) with hr_def
  have hPsA : ∀ z ∈ Om1 X x0 g1, ContDiffAt ℝ ∞ PL z := fun z hz =>
    (hPs.contDiffAt (hU.mem_nhds hz)).sub (logDens_contDiffAt hz.1)
  have hrhA : ∀ z ∈ Om1 X x0 g1, ContDiffAt ℝ ∞ (rhF X x0) z := fun z hz => rhF_contDiffAt hz.1
  have hlevi : ∀ y ∈ Om1 X x0 g1, ∀ ξ, (leviV (nd X) (fun w => (ph w : ℂ)) y ξ).re =
      (leviV (nd X) (fun w => (PL w : ℂ)) y ξ).re +
        (-bb) * (leviV (nd X) (fun w => ((rhF X x0 w : ℝ) : ℂ)) y ξ).re := by
    intro y hy ξ
    have h1 := ReciprocityTheory.L2DbarEstimates.Y.LocalMaximumSecondDerivative.leviV_ofReal_add (f := PL) (g := fun w => (-bb) * rhF X x0 w)
      ((hPsA y hy).of_le (WithTop.coe_le_coe.2 le_top)) ((contDiffAt_const.mul (hrhA y hy)).of_le (WithTop.coe_le_coe.2 le_top)) ξ
    have h2 := ReciprocityTheory.L2DbarEstimates.Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul (-bb) ((hrhA y hy).of_le (WithTop.coe_le_coe.2 le_top)) ξ
    rw [h1, h2, Complex.add_re, Complex.re_ofReal_mul]
  have hpsh : ∀ y ∈ Om1 X x0 g1, ∀ ξ, 0 ≤ (leviV (nd X) (fun w => (ph w : ℂ)) y ξ).re := by
    intro y hy ξ
    rw [hlevi y hy ξ]
    have h1 := hLev y hy.1 hy.2 ξ
    have h2 := levi_rh_nonneg hGrad hx0 hy.1 ξ
    nlinarith
  have hph : ContDiffOn ℝ ∞ ph (Om1 X x0 g1) := fun z hz =>
    ((hPsA z hz).add (contDiffAt_const.mul (hrhA z hz))).contDiffWithinAt
  have hg : DifferentiableOn ℂ (fun z => f0 (cpt X x0 z)) (OmF X x0) := hol_comp X x0 hf0
  have hgc : ContDiffOn ℂ ∞ (fun z => f0 (cpt X x0 z)) (OmF X x0) := contDiffOn_of_differentiableOn _ _ _ (isOpen_OmF X x0) hg
  have hF0 : ContDiffOn ℝ ∞ F0 (Om1 X x0 g1) := fun z hz =>
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (ka_contDiffAt bb hz.1)).mul
      ((hgc.contDiffAt ((isOpen_OmF X x0).mem_nhds hz.1)).restrict_scalars ℝ)).contDiffWithinAt
  have hrc : ContinuousOn hr (Om1 X x0 g1) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact fun z hz => ((ka_contDiffAt bb hz.1).continuousAt.pow 2).continuousWithinAt
    · exact (hg.continuousOn.mono hsubU).norm.pow 2
  have hr0 : ∀ y ∈ Om1 X x0 g1, 0 ≤ hr y := fun y _ => mul_nonneg hq0 (by positivity)
  have hineq : ∀ y ∈ Om1 X x0 g1, ∀ ξ : Fin (nd X) → ℂ,
      ‖∑ j, wdb (nd X) j F0 y * conj (ξ j)‖ ^ 2 ≤ hr y * (leviV (nd X) (fun w => (ph w : ℂ)) y ξ).re := by
    intro y hy ξ
    rw [hF0_def, dbar_ka X x0 bb hf0 hy.1 ξ, hlevi y hy ξ]
    set s := ∑ j, wd (nd X) j (fun w => ((rhF X x0 w : ℝ) : ℂ)) y * ξ j
    have hG := hGrad r X x0 hx0 y hy.1 ξ
    have hL := hLev y hy.1 hy.2 ξ
    have e1 : ‖((-bb * kaF X x0 bb y : ℝ) : ℂ) * f0 (cpt X x0 y) * conj s‖ ^ 2 =
        bb ^ 2 * kaF X x0 bb y ^ 2 * ‖f0 (cpt X x0 y)‖ ^ 2 * Complex.normSq s := by
      rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, mul_pow, mul_pow, Real.norm_eq_abs,
        sq_abs]
      simp only [Complex.sq_norm]
      ring
    rw [e1]
    calc bb ^ 2 * kaF X x0 bb y ^ 2 * ‖f0 (cpt X x0 y)‖ ^ 2 * Complex.normSq s
        ≤ bb ^ 2 * kaF X x0 bb y ^ 2 * ‖f0 (cpt X x0 y)‖ ^ 2 *
            (C * (leviV (nd X) (fun w => ((rhF X x0 w : ℝ) : ℂ)) y ξ).re) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = hr y * ((m - bb) * (leviV (nd X) (fun w => ((rhF X x0 w : ℝ) : ℂ)) y ξ).re) := by
          simp only [hr_def]; linear_combination (kaF X x0 bb y ^ 2 * ‖f0 (cpt X x0 y)‖ ^ 2 *
            (leviV (nd X) (fun w => ((rhF X x0 w : ℝ) : ℂ)) y ξ).re) * (-key)
      _ ≤ hr y * ((leviV (nd X) (fun w => (PL w : ℂ)) y ξ).re +
            (-bb) * (leviV (nd X) (fun w => ((rhF X x0 w : ℝ) : ℂ)) y ξ).re) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (hr0 y hy)
  obtain ⟨F', hF', hest⟩ := horm_open hU S hSz ph F0 hr hph hpsh hF0 hrc hr0 hineq
  refine ⟨F', hF', ?_⟩
  rw [setLIntegral_muF X x0 hU.measurableSet hsubU, setLIntegral_muF X x0 hU.measurableSet hsubU,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq ?_) (hest.trans (le_of_eq ?_))
  · refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
    have hd := densF_pos hz.1
    have hk : 0 < kaF X x0 bb z := Real.exp_pos _
    rw [hWPs z hz.1 hz.2, ofReal_mul_ofReal_nonneg (by positivity), ofReal_mul_ofReal_nonneg hd.le, hph_def]
    simp only
    rw [exp_ph X x0 (fun w => Ps (cpt X x0 w)) bb hz.1]
    simp only [hF0_def]
    congr 1
    field_simp
  · refine setLIntegral_congr_fun hU.measurableSet fun z hz => ?_
    have hd := densF_pos hz.1
    have hk : 0 < kaF X x0 bb z := Real.exp_pos _
    rw [hWPs z hz.1 hz.2, ← ENNReal.ofReal_mul (hr0 z hz),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ kaF X x0 bb z * ‖f0 (cpt X x0 z)‖ ^ 2),
      ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hq0, hph_def]
    simp only
    rw [exp_ph X x0 (fun w => Ps (cpt X x0 w)) bb hz.1, hr_def]
    congr 1
    field_simp
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC
