-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.vanishAtS_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:14:43.102073+00:00
-- url     : https://prove2.me/submissions/f8dcb892-72ca-46bd-bba3-870685c107ed

import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_08.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_VanishAtSStatementPf
import Theorems.hex_9c.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_bigO_of_diff
import Theorems.hex_6d.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_lower_of_det
import Theorems.hex_29.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_crit_div
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
  Filter ReciprocityTheory.ChartRestriction.G.AR.Up.VanishPf
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution : VanishAtSStatement (E := E) := by
  intro r X x1 hn _ _ u w0 s ρ hρ hu hs _ _ hs0 hdet hint
  by_contra hne
  have hb : ball (0 : V (nd X)) ρ ∈ 𝓝 (0 : V (nd X)) := ball_mem_nhds 0 hρ
  set a := ‖u x1‖ with ha
  have ha0 : 0 < a := norm_pos_iff.mpr hne

  have ev1 : ∀ᶠ z in 𝓝 (0 : V (nd X)), a / 2 < ‖u (cpt X x1 z)‖ := by
    have hc : ContinuousAt (fun z => u (cpt X x1 z)) 0 := hu.continuousOn.continuousAt hb
    have h0 : ‖u (cpt X x1 0)‖ = a := by rw [cpt_zero]
    exact hc.norm.eventually (Ioi_mem_nhds (by show a / 2 < ‖u (cpt X x1 0)‖; rw [h0]; linarith))

  set σ : V (nd X) → V (nd X) := fun z => WithLp.toLp 2 fun k => s k (cpt X x1 z) / w0 (cpt X x1 z) with hσ
  have hσ0 : σ 0 = 0 := by
    simp [hσ, cpt_zero, hs0]
    rfl
  obtain ⟨c, hc, ev2⟩ := lower_of_det hn hσ0 hdet

  have hsk : ∀ k, ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : V (nd X)), ‖s k (cpt X x1 z)‖ ≤ C * ‖z‖ := fun k =>
    bigO_of_diff ((hs k).differentiableAt hb) (by rw [cpt_zero, hs0])
  choose C hC using hsk
  obtain ⟨δ0, hδ0, hall⟩ := Metric.eventually_nhds_iff.mp
    (ev1.and (ev2.and ((eventually_all.mpr hC).and (Filter.eventually_of_mem hb fun z hz => hz))))
  set B : ℝ := ∑ k, C k ^ 2 + 1 with hB
  have hB0 : 0 < B := by positivity
  set K : ℝ := (a / 2) ^ 2 * B ^ (-(nd X : ℝ)) with hK
  have hK0 : 0 < K := by positivity
  have hp : -(nd X : ℝ) ≤ 0 := by have : (0 : ℝ) ≤ (nd X : ℝ) := Nat.cast_nonneg _; linarith
  have hpt : ∀ z ∈ ball (0 : V (nd X)) δ0, z ≠ 0 →
      ENNReal.ofReal K * ENNReal.ofReal (‖z‖ ^ (-2 * (nd X : ℝ))) ≤
        ENNReal.ofReal (‖u (cpt X x1 z)‖ ^ 2 * (∑ k, ‖s k (cpt X x1 z)‖ ^ 2) ^ (-(nd X : ℝ))) := by
    intro z hz hz0
    obtain ⟨h1, h2, h3, -⟩ := hall (by simpa using hz)
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set S := ∑ k, ‖s k (cpt X x1 z)‖ ^ 2 with hS
    have hSle : S ≤ B * ‖z‖ ^ 2 := by
      have : S ≤ ∑ k, (C k * ‖z‖) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h3 k) 2
      calc S ≤ ∑ k, (C k * ‖z‖) ^ 2 := this
        _ = (∑ k, C k ^ 2) * ‖z‖ ^ 2 := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ B * ‖z‖ ^ 2 := by rw [hB]; nlinarith [sq_nonneg ‖z‖]
    have hSpos : 0 < S := by
      have hσz : σ z ≠ 0 := by
        intro h0
        have := h2
        rw [h0, norm_zero] at this
        nlinarith
      obtain ⟨k, hk⟩ : ∃ k, s k (cpt X x1 z) / w0 (cpt X x1 z) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hσz
        simp only [hσ, hcon]
        rfl
      have hsk0 : s k (cpt X x1 z) ≠ 0 := fun h => hk (by rw [h, zero_div])
      exact lt_of_lt_of_le (by positivity : 0 < ‖s k (cpt X x1 z)‖ ^ 2)
        (Finset.single_le_sum (f := fun k => ‖s k (cpt X x1 z)‖ ^ 2) (fun k _ => by positivity)
          (Finset.mem_univ k))
    rw [← ENNReal.ofReal_mul hK0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hSp : (B * ‖z‖ ^ 2) ^ (-(nd X : ℝ)) ≤ S ^ (-(nd X : ℝ)) := Real.rpow_le_rpow_of_nonpos hSpos hSle hp
    have hexp : (B * ‖z‖ ^ 2) ^ (-(nd X : ℝ)) = B ^ (-(nd X : ℝ)) * ‖z‖ ^ (-2 * (nd X : ℝ)) := by
      rw [Real.mul_rpow hB0.le (by positivity), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      ring_nf
    have hu2 : (a / 2) ^ 2 ≤ ‖u (cpt X x1 z)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
    calc K * ‖z‖ ^ (-2 * (nd X : ℝ)) = (a / 2) ^ 2 * (B * ‖z‖ ^ 2) ^ (-(nd X : ℝ)) := by rw [hexp, hK]; ring
      _ ≤ ‖u (cpt X x1 z)‖ ^ 2 * S ^ (-(nd X : ℝ)) :=
        mul_le_mul hu2 hSp (by positivity) (by positivity)
  have hne0 : ∀ᵐ z ∂(volume : Measure (V (nd X))), z ≠ 0 := by
    have : Nonempty (Fin (nd X)) := ⟨⟨0, hn⟩⟩
    exact measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  have hsub : ball (0 : V (nd X)) δ0 ⊆ ball (0 : V (nd X)) ρ := fun z hz =>
    (hall (by simpa using hz)).2.2.2
  have hlow : ENNReal.ofReal K * ∫⁻ z in ball (0 : V (nd X)) δ0, ENNReal.ofReal (‖z‖ ^ (-2 * (nd X : ℝ))) ≤
      ∫⁻ z in ball (0 : V (nd X)) ρ, ENNReal.ofReal (‖u (cpt X x1 z)‖ ^ 2 *
        (∑ k, ‖s k (cpt X x1 z)‖ ^ 2) ^ (-(nd X : ℝ))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne0] with z hz hz0
    exact hpt z hz hz0
  rw [crit_div hn hδ0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK0).ne'] at hlow
  exact absurd (lt_of_le_of_lt hlow hint) (lt_irrefl _)
end ReciprocityTheory.ChartRestriction.G.AR.Up
