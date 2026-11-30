-- Prove2me | solution 1 for GlobalTheory.norm_le_sqrt_weight_near_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:17:11.928129+00:00
-- url     : https://prove2.me/submissions/0ca33fe1-feea-4c09-829b-bb013c7f4591

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
import Definitions.hex_d4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeSqrtWeightNearOrthonormal
import Theorems.hex_17.hex_9a.Thm_GlobalTheory_norm_le_sqrt_of_lintegral_ball_le
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f5.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_entry_cd
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_39.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_isOpen_nonvanishingLocus
import Theorems.hex_3f.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_setLIntegral_muF
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
import Theorems.hex_ce.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_dom
import Theorems.hex_30.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_meas
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory
theorem _root_.solution :
    (MeasInvStatement (E := E)) → (∀ (r : ℕ) (X : Data E r) (la : Wt X.Ψ r), ∃ ρ c C : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → cpt X x z ∈ X.dom ∧ c ≤ densF X x z ∧ densF X x z ≤ C ∧ c ≤ X.nfac la (cpt X x z) ∧ X.nfac la (cpt X x z) ≤ C) → (NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) → (∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ (la : Wt X.Ψ r) (W : Frame X.Ψ r → ℝ≥0∞) (bb : ℝ) (κ : Frame X.Ψ r → ℝ), (Measurable κ ∧ (∀ x ∈ X.dom, 0 < κ x ∧ κ x ≤ 1) ∧ (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, κ (rmul x b) = κ x) ∧ (∀ z ∈ OmF X x0, κ (cpt X x0 z) = kaF X x0 bb z) ∧ (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ X.dom, ∑' γ : X.Γ, ENNReal.ofReal (Real.sqrt (κ (lact γ.1 x))) ≤ C) ∧ ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → κ (cpt X x z) ≤ C * κ x) → IsMetricW X la W → WLower X la W → ∀ (F : V (nd X) → ℂ) (P : Frame X.Ψ r → ℂ), InAt X x0 W bb F → IsBEq X la P → (∀ z ∈ OmF X x0, P (cpt X x0 z) = F z) → ∃ ρ C : ℝ, 0 < ρ ∧ ∀ x, IsOrth X x → ∀ z : V (nd X), ‖z‖ < ρ → cpt X x z ∈ X.dom ∧ ‖P (cpt X x z)‖ ≤ C * Real.sqrt (κ x)) := by
  intro hMI hU _ r X x0 hx0 la W bb κ hκ hW hWL F P hIn hP hPF
  obtain ⟨hκm, hκpos, hκB, hκF, -, ρ2, C2, hρ2, hκC⟩ := hκ
  obtain ⟨ρ1, c1, C1, hρ1, hc1, hUx⟩ := hU r X la
  obtain ⟨cW, hcW, hWlow⟩ := hWL
  unfold InAt at hIn
  classical

  obtain ⟨φ, hφeq⟩ : ∃ φ : Frame X.Ψ r → ℝ≥0∞,
      φ = ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE.phiF X P fun y => W y / ENNReal.ofReal (κ y) := ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφeq]
    exact ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE.phiF_meas X hP.1.continuousOn (hW.1.div hκm.ennreal_ofReal)
  have hφdom : ∀ y ∈ X.dom, φ y = ENNReal.ofReal (‖P y‖ ^ 2) * (W y / ENNReal.ofReal (κ y)) := by
    intro y hy
    rw [hφeq]
    exact ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE.phiF_dom X P _ hy
  have hφB : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul y b) = φ y := by
    intro y hy b hb
    rw [hφdom _ (ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS.dom_rmul X hy hb), hφdom y hy, hP.2 y hy b hb,
      hW.2.1 y hy b hb, hκB y hy b hb, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    have h0 : ENNReal.ofReal (‖bchar la b‖ ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (pow_pos (norm_pos_iff.2
        (ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE.bchar_ne X la hb)) 2)).ne'
    simp only [div_eq_mul_inv]
    rw [show ∀ t a w k : ℝ≥0∞, t * a * (w * t⁻¹ * k⁻¹) = (t * t⁻¹) * (a * (w * k⁻¹)) from
      fun t a w k => by ring, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

  have hOm : MeasurableSet (OmF X x0) := by
    have h := ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.isOpen_nonvanishingLocus X x0 (g1 := fun _ => (1 : ℂ))
      (differentiableOn_const 1)
    have he : ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.Om1 X x0 (fun _ => (1 : ℂ)) = OmF X x0 := by
      ext z
      simp [ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.Om1]
    exact (he ▸ h).measurableSet
  have hae : ∀ᵐ z ∂muF X x0, z ∈ OmF X x0 := by
    unfold muF
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hOm)
  obtain ⟨I, hIeq⟩ : ∃ I, I = ∫⁻ z, φ (cpt X x0 z) ∂muF X x0 := ⟨_, rfl⟩
  have hI : I < ⊤ := by
    rw [hIeq]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hIn
    filter_upwards [hae] with z hz
    have hka : 0 < kaF X x0 bb z := Real.exp_pos _
    rw [hφdom _ hz, hPF z hz, hκF z hz, ENNReal.ofReal_div_of_pos hka]
    simp only [div_eq_mul_inv]
    ring

  obtain ⟨C2', hC2'eq⟩ : ∃ C2' : ℝ, C2' = max C2 1 := ⟨_, rfl⟩
  have hC2' : 0 < C2' := hC2'eq ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨m, hmeq⟩ : ∃ m : ℝ, m = cW * c1 ^ 2 := ⟨_, rfl⟩
  have hm : 0 < m := hmeq ▸ mul_pos hcW (pow_pos hc1 2)
  obtain ⟨A, hAeq⟩ : ∃ A : ℝ, A = C2' / (m * c1) := ⟨_, rfl⟩
  have hA : 0 < A := hAeq ▸ div_pos hC2' (mul_pos hm hc1)
  obtain ⟨ρ, hρeq⟩ : ∃ ρ : ℝ, ρ = min ρ1 ρ2 / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρeq ▸ half_pos (lt_min hρ1 hρ2)
  have h2ρ : 2 * ρ = min ρ1 ρ2 := by rw [hρeq]; ring
  have hρ1' : 2 * ρ ≤ ρ1 := h2ρ ▸ min_le_left _ _
  have hρ2' : 2 * ρ ≤ ρ2 := h2ρ ▸ min_le_right _ _
  refine ⟨ρ, Real.sqrt (I.toReal / (volume (Metric.ball (0 : V (nd X)) ρ)).toReal) * Real.sqrt A,
    hρ, ?_⟩
  intro x hx z hz
  have hxdom : x ∈ X.dom := ReciprocityTheory.ChartRestriction.G.AR.Up.IW.orth_mem_dom X x hx
  have hκx : 0 < κ x := (hκpos x hxdom).1
  have hsmall : ∀ w : V (nd X), ‖w‖ < 2 * ρ → cpt X x w ∈ X.dom ∧ c1 ≤ densF X x w ∧
      c1 ≤ X.nfac la (cpt X x w) ∧ κ (cpt X x w) ≤ C2' * κ x := by
    intro w hw
    obtain ⟨h1, h2, -, h4, -⟩ := hUx x hx w (by linarith)
    refine ⟨h1, h2, h4, ?_⟩
    exact (hκC x hx w (by linarith)).trans
      (mul_le_mul_of_nonneg_right (hC2'eq ▸ le_max_left _ _) hκx.le)
  refine ⟨(hsmall z (by linarith)).1, ?_⟩
  have hIx : ∫⁻ w, φ (cpt X x w) ∂muF X x = I := by
    rw [hIeq]
    exact (hMI r X x0 x hx0 hx φ hφm hφB).symm
  have hball : ∀ w ∈ Metric.ball z ρ, ‖w‖ < 2 * ρ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le w z
    linarith

  have hcpt : Differentiable ℂ (fun w : V (nd X) => cpt X x w) := by
    refine differentiable_pi.2 fun τ => differentiable_pi.2 fun a => differentiable_pi.2 fun b => ?_
    exact (ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_entry_cd X x τ a b).differentiable (by simp)
  have hu : DifferentiableOn ℂ (fun w => P (cpt X x w)) (Metric.ball z ρ) :=
    hP.1.comp hcpt.differentiableOn fun w hw => (hsmall w (hball w hw)).1

  have hpt : ∀ w ∈ Metric.ball z ρ, ENNReal.ofReal (‖P (cpt X x w)‖ ^ 2) ≤
      ENNReal.ofReal (A * κ x) * (ENNReal.ofReal (densF X x w) * φ (cpt X x w)) := by
    intro w hw
    obtain ⟨hd, hdens, hnf, hκw⟩ := hsmall w (hball w hw)
    have hκw0 : 0 < κ (cpt X x w) := (hκpos _ hd).1
    have hn0 : 0 < X.nfac la (cpt X x w) := lt_of_lt_of_le hc1 hnf
    have hWw : ENNReal.ofReal m ≤ W (cpt X x w) := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hWlow _ hd)
      have he : -phla X la (cpt X x w) = Real.log (X.nfac la (cpt X x w) ^ 2) := by
        rw [phla, Real.log_pow]
        push_cast
        ring
      rw [he, Real.exp_log (pow_pos hn0 2), hmeq]
      have := hc1.le
      gcongr
    have key : ENNReal.ofReal (A * κ x) *
        (ENNReal.ofReal c1 * (ENNReal.ofReal m / ENNReal.ofReal (C2' * κ x))) = 1 := by
      rw [← ENNReal.ofReal_div_of_pos (mul_pos hC2' hκx), ← ENNReal.ofReal_mul hc1.le,
        ← ENNReal.ofReal_mul (mul_pos hA hκx).le, ← ENNReal.ofReal_one]
      congr 1
      rw [hAeq]
      have := hm.ne'
      have := hc1.ne'
      have := hC2'.ne'
      have := hκx.ne'
      field_simp
    calc ENNReal.ofReal (‖P (cpt X x w)‖ ^ 2)
        = ENNReal.ofReal (A * κ x) *
            (ENNReal.ofReal c1 * (ENNReal.ofReal m / ENNReal.ofReal (C2' * κ x))) *
            ENNReal.ofReal (‖P (cpt X x w)‖ ^ 2) := by rw [key, one_mul]
      _ ≤ ENNReal.ofReal (A * κ x) *
            (ENNReal.ofReal (densF X x w) * (W (cpt X x w) / ENNReal.ofReal (κ (cpt X x w)))) *
            ENNReal.ofReal (‖P (cpt X x w)‖ ^ 2) := by gcongr
      _ = ENNReal.ofReal (A * κ x) * (ENNReal.ofReal (densF X x w) * φ (cpt X x w)) := by
        rw [hφdom _ hd]
        ring
  have hint : ∫⁻ w in Metric.ball z ρ, ENNReal.ofReal (‖P (cpt X x w)‖ ^ 2) ≤
      ENNReal.ofReal (A * κ x) * I := by
    calc ∫⁻ w in Metric.ball z ρ, ENNReal.ofReal (‖P (cpt X x w)‖ ^ 2)
        ≤ ∫⁻ w in Metric.ball z ρ,
            ENNReal.ofReal (A * κ x) * (ENNReal.ofReal (densF X x w) * φ (cpt X x w)) :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal (A * κ x) *
            ∫⁻ w in Metric.ball z ρ, ENNReal.ofReal (densF X x w) * φ (cpt X x w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (A * κ x) * ∫⁻ w in Metric.ball z ρ, φ (cpt X x w) ∂muF X x := by
          rw [ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC.setLIntegral_muF X x measurableSet_ball
            (fun w hw => (hsmall w (hball w hw)).1)]
      _ ≤ ENNReal.ofReal (A * κ x) * I := by
          gcongr
          rw [← hIx]
          exact setLIntegral_le_lintegral _ _
  have hfin := norm_le_sqrt_of_lintegral_ball_le (nd X) z hρ (mul_pos hA hκx).le
    (fun w => P (cpt X x w)) hu hI hint
  rw [Real.sqrt_mul hA.le, ← mul_assoc] at hfin
  exact hfin
end GlobalTheory
