-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_bounds_on_ball_2028f2c66878
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:08:36.223122+00:00
-- url     : https://prove2.me/submissions/a19451c8-5de9-4282-815d-9194f0909b73

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
import Theorems.hex_ae.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_comp_le_2ae2e4a5bed8
import Theorems.hex_31.hex_af.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_image_le_80902e877c6a
import Theorems.hex_85.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_det_restrictScalars_8ae29f690008
import Theorems.hex_a5.hex_94.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShellSq_nonneg_d31512135880
import Theorems.hex_90.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_norm_le_sqrt_365833959e3d
import Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_upper_279b9327e06d
import Theorems.hex_33.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_lower_147eb87b13c0
import Theorems.hex_a2.hex_43.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_round_889cb7019308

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
theorem _root_.solution (hP : ShellPolar.Statement) {D : ℕ} (hD : 1 ≤ D)
    {V : Set (Fin D → ℂ)} {z₀ : Fin D → ℂ} {w : (Fin D → ℂ) → Fin D → ℂ}
    {F σ : (Fin D → ℂ) → ℝ} {r ρ η τ ε F₀ σ₀ J₀ : ℝ} (hV : MeasurableSet V)
    (hNV : Metric.ball z₀ r ⊆ V) (hinj : InjOn w (Metric.ball z₀ r))
    (hder : ∀ z ∈ Metric.ball z₀ r, HasFDerivAt w (fderiv ℂ w z) z)
    (hρ : 0 < ρ) (hρN : Metric.ball 0 ρ ⊆ w '' Metric.ball z₀ r)
    (hF0 : ∀ z ∈ V, 0 ≤ F z)
    (hFb : ∀ z ∈ Metric.ball z₀ r, F₀ - τ ≤ F z ∧ F z ≤ F₀ + τ)
    (hσb : ∀ z ∈ Metric.ball z₀ r, σ₀ - τ ≤ σ z ∧ σ z ≤ σ₀ + τ)
    (hJb : ∀ z ∈ Metric.ball z₀ r,
      J₀ - τ ≤ ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 ∧
      ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 ≤ J₀ + τ)
    (hη : ∀ z ∈ V, r ≤ dist z z₀ → η ≤ localShellSq (w z) * σ z)
    (hτ : 0 < τ) (hτσ : 3 * τ < σ₀) (hτJ : τ < J₀)
    (hε : 0 < ε) (hεη : ε ^ 2 < η) (hερ : ε ^ 2 < ρ ^ 2 * (σ₀ + τ)) :
    ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
        (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ)))) ≤
      ∫⁻ z in V, ENNReal.ofReal (F z * ((localShellSq (w z) * σ z) ^ D)⁻¹ *
        extShell ε (localShellSq (w z) * σ z)) ∧
    ∫⁻ z in V, ENNReal.ofReal (F z * ((localShellSq (w z) * σ z) ^ D)⁻¹ *
        extShell ε (localShellSq (w z) * σ z)) ≤
      ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹ * (J₀ - τ)⁻¹ *
        (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ + τ) / (σ₀ - τ)))) := by
  have hNm : MeasurableSet (Metric.ball z₀ r) := measurableSet_ball
  have hf' : ∀ z ∈ Metric.ball z₀ r, HasFDerivWithinAt w ((fderiv ℂ w z).restrictScalars ℝ)
      (Metric.ball z₀ r) z := fun z hz => ((hder z hz).restrictScalars ℝ).hasFDerivWithinAt
  have hJdet : ∀ z, |((fderiv ℂ w z).restrictScalars ℝ).det| =
      ‖LinearMap.det (fderiv ℂ w z : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 :=
    fun z => localShell_det_restrictScalars _
  have hC0 : 0 ≤ Real.pi ^ D / ((D - 1).factorial : ℝ) := by positivity
  have hσm : 0 < σ₀ - τ := by linarith
  have hσp : 0 < σ₀ + τ := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  set G : (Fin D → ℂ) → ENNReal := fun z => ENNReal.ofReal (F z * ((localShellSq (w z) * σ z) ^ D)⁻¹ *
    extShell ε (localShellSq (w z) * σ z)) with hG
  set k : ℝ → ENNReal := fun x => ENNReal.ofReal ((x ^ D)⁻¹) with hk

  have hIN : ∫⁻ z in V, G z = ∫⁻ z in Metric.ball z₀ r, G z := by
    have hEq : EqOn G ((Metric.ball z₀ r).indicator G) V := fun z hz => by
      by_cases hzN : z ∈ Metric.ball z₀ r
      · rw [indicator_of_mem hzN]
      · rw [indicator_of_notMem hzN]
        have hd : r ≤ dist z z₀ := not_lt.1 hzN
        have ht := hη z hz hd
        simp only [hG, extShell]
        rw [indicator_of_notMem (fun h => by linarith [h.2]), mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hV hEq, lintegral_indicator hNm, Measure.restrict_restrict hNm,
      inter_eq_left.2 hNV]

  have hup : ∫⁻ z in Metric.ball z₀ r, G z ≤
      ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹ * (J₀ - τ)⁻¹ *
        (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ + τ) / (σ₀ - τ)))) := by
    have hah : 0 < ε ^ 2 / (2 * (σ₀ + τ)) := div_pos hε2 (by linarith)
    have habh : ε ^ 2 / (2 * (σ₀ + τ)) ≤ ε ^ 2 / (σ₀ - τ) :=
      div_le_div_of_nonneg_left hε2.le hσm (by linarith)
    have hratio : ε ^ 2 / (σ₀ - τ) / (ε ^ 2 / (2 * (σ₀ + τ))) = 2 * (σ₀ + τ) / (σ₀ - τ) := by
      field_simp
    have hX : 0 ≤ Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ + τ) / (σ₀ - τ)) :=
      mul_nonneg hC0 (Real.log_nonneg ((one_le_div hσm).2 (by linarith)))
    have hB : 0 ≤ (J₀ - τ)⁻¹ := inv_nonneg.2 (by linarith)
    calc ∫⁻ z in Metric.ball z₀ r, G z
        ≤ ∫⁻ z in Metric.ball z₀ r, ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹) *
            (Icc (ε ^ 2 / (2 * (σ₀ + τ))) (ε ^ 2 / (σ₀ - τ))).indicator k (localShellSq (w z)) :=
          setLIntegral_mono' hNm fun z hz => localShell_pointwise_upper D (hF0 z (hNV hz))
            (hFb z hz).2 hσm (hσb z hz).1 (hσb z hz).2 (localShellSq_nonneg _) hε
      _ = ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹) * ∫⁻ z in Metric.ball z₀ r,
            (Icc (ε ^ 2 / (2 * (σ₀ + τ))) (ε ^ 2 / (σ₀ - τ))).indicator k (localShellSq (w z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹) * (ENNReal.ofReal (J₀ - τ)⁻¹ *
            ∫⁻ u in w '' Metric.ball z₀ r,
              (Icc (ε ^ 2 / (2 * (σ₀ + τ))) (ε ^ 2 / (σ₀ - τ))).indicator k (localShellSq u)) :=
          mul_le_mul_right (localShell_lintegral_comp_le volume hNm hf' hinj (by linarith)
            (fun z hz => by rw [hJdet]; exact (hJb z hz).1) _) _
      _ ≤ ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹) * (ENNReal.ofReal (J₀ - τ)⁻¹ *
            ∫⁻ u, (Icc (ε ^ 2 / (2 * (σ₀ + τ))) (ε ^ 2 / (σ₀ - τ))).indicator k (localShellSq u)) :=
          mul_le_mul_right (mul_le_mul_right (setLIntegral_le_lintegral _ _) _) _
      _ = _ := by
          rw [localShell_round hP hD hah habh, hratio,
            show (F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹ * (J₀ - τ)⁻¹ *
                (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ + τ) / (σ₀ - τ))) =
              (F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹ * ((J₀ - τ)⁻¹ *
                (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ + τ) / (σ₀ - τ))))
              by ring, ENNReal.ofReal_mul' (mul_nonneg hB hX), ENNReal.ofReal_mul' hX]

  have hlo : ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
        (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ)))) ≤
      ∫⁻ z in Metric.ball z₀ r, G z := by
    have hal : 0 < ε ^ 2 / (2 * (σ₀ - τ)) := div_pos hε2 (by linarith)
    have habl : ε ^ 2 / (2 * (σ₀ - τ)) ≤ ε ^ 2 / (σ₀ + τ) :=
      div_le_div_of_nonneg_left hε2.le hσp (by linarith)
    have hratio : ε ^ 2 / (σ₀ + τ) / (ε ^ 2 / (2 * (σ₀ - τ))) = 2 * (σ₀ - τ) / (σ₀ + τ) := by
      field_simp
    have hY : 0 ≤ Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ)) :=
      mul_nonneg hC0 (Real.log_nonneg ((one_le_div hσp).2 (by linarith)))
    have hB : 0 ≤ (J₀ + τ)⁻¹ := inv_nonneg.2 (by linarith)
    have hsub : ∀ u : Fin D → ℂ,
        (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator k (localShellSq u) ≠ 0 →
        u ∈ w '' Metric.ball z₀ r := fun u hu => by
      have hm : localShellSq u ∈ Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ)) := by
        by_contra h
        exact hu (indicator_of_notMem h _)
      have hb : ε ^ 2 / (σ₀ + τ) < ρ ^ 2 := (div_lt_iff₀ hσp).2 hερ
      apply hρN
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (localShell_norm_le_sqrt u)
        ((Real.sqrt_lt' hρ).2 (lt_of_le_of_lt hm.2 hb))
    have hW : ∫⁻ u in w '' Metric.ball z₀ r,
        (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator k (localShellSq u) =
        ENNReal.ofReal (Real.pi ^ D / ((D - 1).factorial : ℝ) *
          Real.log (2 * (σ₀ - τ) / (σ₀ + τ))) := by
      rw [← hratio, ← localShell_round hP hD hal habl]
      exact setLIntegral_eq_of_support_subset fun u hu => hsub u hu
    have hJ : 0 < J₀ + τ := by linarith
    calc ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
          (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ))))
        = ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹) * (ENNReal.ofReal (J₀ + τ)⁻¹ *
            ∫⁻ u in w '' Metric.ball z₀ r,
              (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator k (localShellSq u)) := by
          rw [hW, show (F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ * (J₀ + τ)⁻¹ *
                (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ))) =
              (F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹ * ((J₀ + τ)⁻¹ *
                (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (2 * (σ₀ - τ) / (σ₀ + τ))))
              by ring, ENNReal.ofReal_mul' (mul_nonneg hB hY), ENNReal.ofReal_mul' hY]
      _ ≤ ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹) * (ENNReal.ofReal (J₀ + τ)⁻¹ *
            (ENNReal.ofReal (J₀ + τ) * ∫⁻ z in Metric.ball z₀ r,
              (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator k (localShellSq (w z)))) :=
          mul_le_mul_right (mul_le_mul_right (localShell_lintegral_image_le volume hNm hf' hinj
            (fun z hz => by rw [hJdet]; exact (hJb z hz).2) _) _) _
      _ = ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹) * ∫⁻ z in Metric.ball z₀ r,
              (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator k (localShellSq (w z)) := by
          rw [← mul_assoc (ENNReal.ofReal (J₀ + τ)⁻¹), ← ENNReal.ofReal_mul hB,
            inv_mul_cancel₀ hJ.ne', ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ z in Metric.ball z₀ r, ENNReal.ofReal ((F₀ - τ) * ((σ₀ + τ) ^ D)⁻¹) *
              (Icc (ε ^ 2 / (2 * (σ₀ - τ))) (ε ^ 2 / (σ₀ + τ))).indicator k (localShellSq (w z)) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ z in Metric.ball z₀ r, G z :=
          setLIntegral_mono' hNm fun z hz => localShell_pointwise_lower D (hF0 z (hNV hz))
            (hFb z hz).1 hσm (hσb z hz).1 (hσb z hz).2 hε
  exact ⟨hlo.trans_eq hIN.symm, hIN.trans_le hup⟩
end GroundTheory.Heights₂.Heights.EffectiveHS
