-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.l1BallDensity_signs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:49:46.08939+00:00
-- url     : https://prove2.me/submissions/705ee6ef-c822-41d2-ae23-102077811d39

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
import Theorems.hex_5d.hex_bc.Thm_Formalism_MainNotions_S_Gauge_setForm
import Theorems.hex_05.hex_f6.Thm_Formalism_MainNotions_S_Gauge_l1B_subset_ball_two_mul
import Theorems.hex_88.hex_d4.Thm_Formalism_MainNotions_S_Gauge_isOpen_l1B
import Theorems.hex_83.hex_8e.Thm_Formalism_MainNotions_S_Gauge_zero_mem_l1B
import Theorems.hex_c7.hex_af.Thm_Formalism_MainNotions_S_Gauge_chartJac_thetaExp_zero
import Theorems.hex_d5.hex_61.Thm_Formalism_MainNotions_S_Gauge_continuous_chartJac_thetaExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : L1BallDensity ε := by
  obtain ⟨s, hs, _, hT⟩ := setForm ε
  have hJ : Tendsto (fun r : ℝ => (∫⁻ t in l1B ε r, jd ε t) / volume (l1B ε r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [ENNReal.tendsto_nhds ENNReal.one_ne_top]
    intro e he
    obtain ⟨δ0, _, h0δ, hδe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
    have hδ0p : 0 < δ0 := ENNReal.ofReal_pos.1 h0δ
    have hδp : 0 < min δ0 (1 / 2) := lt_min hδ0p (by norm_num)
    have hδ1 : min δ0 (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hδe' : ENNReal.ofReal (min δ0 (1 / 2)) ≤ e := (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hδe.le
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 ((continuous_chartJac_thetaExp ε).continuousAt (x := 0))
      (min δ0 (1 / 2)) hδp
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / 2 by linarith)] with r hr
    have hsub : l1B ε r ⊆ Metric.ball 0 η :=
      (l1B_subset_ball_two_mul ε r).trans (Metric.ball_subset_ball (by linarith [hr.2]))
    have hbd : ∀ t ∈ l1B ε r, |chartJac (thetaExp ε) t - 1| < min δ0 (1 / 2) := by
      intro t ht
      have h := hcont (show dist t 0 < η from hsub ht)
      rwa [chartJac_thetaExp_zero, Real.dist_eq] at h
    have hm : MeasurableSet (l1B ε r) := (isOpen_l1B ε r).measurableSet
    have hV0 : volume (l1B ε r) ≠ 0 := ((isOpen_l1B ε r).measure_pos volume ⟨0, zero_mem_l1B ε hr.1⟩).ne'
    have hVt : volume (l1B ε r) ≠ ∞ := ((measure_mono (l1B_subset_ball_two_mul ε r)).trans_lt measure_ball_lt_top).ne
    have hup : ∫⁻ t in l1B ε r, jd ε t ≤ ENNReal.ofReal (1 + min δ0 (1 / 2)) * volume (l1B ε r) := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hm] with t ht
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 (hbd t ht)).2])
    have hlo : ENNReal.ofReal (1 - min δ0 (1 / 2)) * volume (l1B ε r) ≤ ∫⁻ t in l1B ε r, jd ε t := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hm] with t ht
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 (hbd t ht)).1])
    constructor
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt)]
      refine le_trans ?_ hlo
      gcongr
      rw [ENNReal.ofReal_sub 1 hδp.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hδe' 1
    · rw [ENNReal.div_le_iff hV0 hVt]
      refine hup.trans ?_
      gcongr
      rw [ENNReal.ofReal_add zero_le_one hδp.le, ENNReal.ofReal_one]
      gcongr
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (gaugeU ε) * ((∫⁻ t in l1B ε r, jd ε t) / volume (l1B ε r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (gaugeU ε) * 1)) :=
    ENNReal.Tendsto.const_mul hJ (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < s / 2 by linarith)] with r hr
  rw [hT _ ((l1B_subset_ball_two_mul ε r).trans (Metric.ball_subset_ball (by linarith [hr.2]))) (isOpen_l1B ε r).measurableSet,
    mul_div_assoc]
end Formalism.MainNotions.S.Gauge
