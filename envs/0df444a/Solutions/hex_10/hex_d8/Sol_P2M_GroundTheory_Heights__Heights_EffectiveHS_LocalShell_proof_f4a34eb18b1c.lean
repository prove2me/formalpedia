-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_LocalShell_proof_f4a34eb18b1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:37.697909+00:00
-- url     : https://prove2.me/submissions/9a956d57-2d78-4890-b723-5080a5239cee

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
import Theorems.hex_4c.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_tendsto_of_param_sandwich_16da0c725d90
import Theorems.hex_1d.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_bounds_on_ball_2028f2c66878
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace LocalShell
theorem _root_.solution (hP : ShellPolar.Statement) : LocalShell.Statement := by
  intro D hD V z₀ w F σ hV hz₀ hw hw0 hdet hF hF0 hσ hσ0 hlow
  have hVn : V ∈ 𝓝 z₀ := hV.mem_nhds hz₀
  have hs0 : 0 < σ z₀ := hσ0 z₀ hz₀
  have hJc : ContinuousAt
      (fun z => ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2) z₀ :=
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (hw.fderiv z₀ hz₀).continuousAt).norm).pow 2
  have hJ0' : 0 < ‖LinearMap.det (fderiv ℂ w z₀ : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 hdet) 2
  obtain ⟨J₀, hJ₀⟩ : ∃ J : ℝ,
      ‖LinearMap.det (fderiv ℂ w z₀ : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 = J := ⟨_, rfl⟩
  rw [hJ₀]
  have hJ0 : 0 < J₀ := hJ₀ ▸ hJ0'
  set C := Real.pi ^ D / ((D - 1).factorial : ℝ) with hC

  have hstrict : HasStrictFDerivAt w
      ((fderiv ℂ w z₀).toContinuousLinearEquivOfDetNeZero hdet :
        (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)) z₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hw z₀ hz₀).hasStrictFDerivAt
  set Φ := hstrict.toOpenPartialHomeomorph w with hΦ
  have hSn : Φ.source ∈ 𝓝 z₀ := Φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source
  have hFc : ContinuousAt F z₀ := hF.continuousAt hVn
  have hσc : ContinuousAt σ z₀ := hσ.continuousAt hVn

  have hlim0 : F z₀ / σ z₀ ^ D / J₀ * C * Real.log 2 = (F z₀ - 0) * ((σ z₀ + 0) ^ D)⁻¹ *
      (J₀ + 0)⁻¹ * (C * Real.log (2 * (σ z₀ - 0) / (σ z₀ + 0))) := by
    rw [sub_zero, add_zero, add_zero, sub_zero, mul_div_assoc, div_self hs0.ne', mul_one]
    ring
  have hlim1 : F z₀ / σ z₀ ^ D / J₀ * C * Real.log 2 = (F z₀ + 0) * ((σ z₀ - 0) ^ D)⁻¹ *
      (J₀ - 0)⁻¹ * (C * Real.log (2 * (σ z₀ + 0) / (σ z₀ - 0))) := by
    rw [sub_zero, add_zero, sub_zero, add_zero, mul_div_assoc, div_self hs0.ne', mul_one]
    ring
  have e2 : 2 * σ z₀ / σ z₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hs0.ne') hs0.ne'
  refine localShell_tendsto_of_param_sandwich
    (lo := fun τ => ENNReal.ofReal ((F z₀ - τ) * ((σ z₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
      (C * Real.log (2 * (σ z₀ - τ) / (σ z₀ + τ)))))
    (hi := fun τ => ENNReal.ofReal ((F z₀ + τ) * ((σ z₀ - τ) ^ D)⁻¹ * (J₀ - τ)⁻¹ *
      (C * Real.log (2 * (σ z₀ + τ) / (σ z₀ - τ))))) ?_ ?_ ?_
  · rw [hlim0]
    have e1 : σ z₀ + 0 ≠ 0 := by rw [add_zero]; exact hs0.ne'
    have e3 : J₀ + 0 ≠ 0 := by rw [add_zero]; exact hJ0.ne'
    have e4 : 2 * (σ z₀ - 0) / (σ z₀ + 0) ≠ 0 := by rw [sub_zero, add_zero]; exact e2
    have hc : ContinuousAt (fun τ : ℝ => (F z₀ - τ) * ((σ z₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
        (C * Real.log (2 * (σ z₀ - τ) / (σ z₀ + τ)))) 0 := by
      apply ContinuousAt.mul
      · apply ContinuousAt.mul
        · apply ContinuousAt.mul
          · fun_prop
          · exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ e1)
        · exact ContinuousAt.inv₀ (by fun_prop) e3
      · apply ContinuousAt.mul continuousAt_const
        exact ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) e1) e4
    exact ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)
  · rw [hlim1]
    have e1 : σ z₀ - 0 ≠ 0 := by rw [sub_zero]; exact hs0.ne'
    have e3 : J₀ - 0 ≠ 0 := by rw [sub_zero]; exact hJ0.ne'
    have e4 : 2 * (σ z₀ + 0) / (σ z₀ - 0) ≠ 0 := by rw [sub_zero, add_zero]; exact e2
    have hc : ContinuousAt (fun τ : ℝ => (F z₀ + τ) * ((σ z₀ - τ) ^ D)⁻¹ * (J₀ - τ)⁻¹ *
        (C * Real.log (2 * (σ z₀ + τ) / (σ z₀ - τ)))) 0 := by
      apply ContinuousAt.mul
      · apply ContinuousAt.mul
        · apply ContinuousAt.mul
          · fun_prop
          · exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ e1)
        · exact ContinuousAt.inv₀ (by fun_prop) e3
      · apply ContinuousAt.mul continuousAt_const
        exact ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) e1) e4
    exact ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)

  · have hm : (0 : ℝ) < min (σ z₀ / 3) J₀ := lt_min (by positivity) hJ0
    filter_upwards [Ioo_mem_nhdsGT hm] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτσ : 3 * τ < σ z₀ := by
      have := lt_of_lt_of_le hτ.2 (min_le_left _ _)
      linarith
    have hτJ : τ < J₀ := lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ V ∧ z ∈ Φ.source ∧ F z ∈ Ioo (F z₀ - τ) (F z₀ + τ) ∧
        σ z ∈ Ioo (σ z₀ - τ) (σ z₀ + τ) ∧
        ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 ∈
          Ioo (J₀ - τ) (J₀ + τ) :=
      Filter.Eventually.and (show ∀ᶠ z in 𝓝 z₀, z ∈ V from hVn)
        (Filter.Eventually.and (show ∀ᶠ z in 𝓝 z₀, z ∈ Φ.source from hSn)
          ((hFc.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
            ((hσc.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
              (hJc.eventually (Ioo_mem_nhds (by beta_reduce; rw [hJ₀]; linarith)
                (by beta_reduce; rw [hJ₀]; linarith))))))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hNV : Metric.ball z₀ r ⊆ V := fun z hz => (hball z hz).1
    have hNS : Metric.ball z₀ r ⊆ Φ.source := fun z hz => (hball z hz).2.1
    have hinj : InjOn w (Metric.ball z₀ r) := Φ.injOn.mono hNS
    have hopen : IsOpen (w '' Metric.ball z₀ r) :=
      Φ.isOpen_image_of_subset_source Metric.isOpen_ball hNS
    have h0 : (0 : Fin D → ℂ) ∈ w '' Metric.ball z₀ r := ⟨z₀, Metric.mem_ball_self hr, hw0⟩
    obtain ⟨ρ, hρ, hρN⟩ := Metric.isOpen_iff.1 hopen 0 h0
    obtain ⟨η, hη, hηV⟩ := hlow r hr
    have hm2 : 0 < min η (ρ ^ 2 * (σ z₀ + τ)) := lt_min hη (mul_pos (by positivity) (by linarith))
    have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsq.eventually (gt_mem_nhds hm2)] with ε hε hε2
    exact localShell_bounds_on_ball hP hD hV.measurableSet hNV hinj
      (fun z hz => (hw z (hNV hz)).differentiableAt.hasFDerivAt) hρ hρN hF0
      (fun z hz => ⟨(hball z hz).2.2.1.1.le, (hball z hz).2.2.1.2.le⟩)
      (fun z hz => ⟨(hball z hz).2.2.2.1.1.le, (hball z hz).2.2.2.1.2.le⟩)
      (fun z hz => ⟨(hball z hz).2.2.2.2.1.le, (hball z hz).2.2.2.2.2.le⟩)
      (fun z hz hd => hηV z hz hd) hτ0 hτσ hτJ hε (lt_of_lt_of_le hε2 (min_le_left _ _))
      (lt_of_lt_of_le hε2 (min_le_right _ _))
end LocalShell
end GroundTheory.Heights₂.Heights.EffectiveHS
