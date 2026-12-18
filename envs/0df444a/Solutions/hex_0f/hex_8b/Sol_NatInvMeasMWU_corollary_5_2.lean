-- Prove2me | solution 1 for NatInvMeasMWU.corollary_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:36:54.817228+00:00
-- url     : https://prove2.me/submissions/ce508ea8-e8ed-49d0-bade-12aea74c98cd

import Theorems.hex_82.hex_b4.Thm_NatInvMeasMWU_theorem_4_1
import Theorems.hex_b7.hex_4c.Thm_NatInvMeasMWU_theorem_4_2
import Theorems.hex_12.hex_8c.Thm_NatInvMeasMWU_mwu_time_average_tendsto
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace MWUFacts
open NatInvMeasMWU

theorem fMWI_continuous (a b : ℝ) : Continuous (fMWI a b) := by
  have hc : ContinuousOn (fMW a b) unitInterval := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    have hD : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := by
      rcases eq_or_lt_of_le h0 with h | h
      · subst h; simpa using (Real.exp_pos (a * (0 - b))).ne'
      · have : 0 ≤ (1 - x) * Real.exp (a * (x - b)) := mul_nonneg (by linarith) hE.le
        linarith
    unfold fMW
    exact (continuousAt_id.div (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const))))) hD).continuousWithinAt
  exact hc.mapsToRestrict (fMW_mapsTo a b)

theorem coe_iterate (a b : ℝ) (x : unitInterval) (k : ℕ) :
    (((fMWI a b)^[k] x : unitInterval) : ℝ) = mwuTraj a b x k := by
  induction k with
  | zero => simp [mwuTraj]
  | succ k ih =>
    rw [Function.iterate_succ_apply', mwuTraj, Function.iterate_succ_apply', ← mwuTraj, ← ih]
    rfl

theorem fMW_fixed (a b : ℝ) : fMW a b b = b := by
  simp [fMW]

end MWUFacts

open NatInvMeasMWU MWUFacts

theorem solution (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (O : ℝ → ℝ)
    (hO : ContinuousOn O unitInterval) :
    (∀ x : unitInterval, 0 < (x : ℝ) → (x : ℝ) < 1 →
      ConvexOn ℝ unitInterval O → ConcaveOn ℝ unitInterval O →
      ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ (omegaLim (fMWI a b) x) = 1 ∧
        MeasurePreserving (fMWI a b) μ μ ∧ ∫ t, O t ∂μ = O b) ∧
    (∀ μ : Measure unitInterval, IsProbabilityMeasure μ → MeasurePreserving (fMWI a b) μ μ →
      μ {t | (t : ℝ) = 0 ∨ (t : ℝ) = 1} = 0 →
      (ConvexOn ℝ unitInterval O → O b ≤ ∫ t, O t ∂μ) ∧
      (ConcaveOn ℝ unitInterval O → ∫ t, O t ∂μ ≤ O b)) := by
  constructor
  · intro x hx0 hx1 hcv hcc
    have hy : Tendsto (fun i : ℕ => timeAvg (fMWI a b) (fun t : unitInterval => (t : ℝ)) (id i) x)
        atTop (𝓝 b) := by
      have := mwu_time_average_tendsto a b ha hb0 hb1 x hx0 hx1
      refine this.congr (fun m => ?_)
      simp [timeAvg, coe_iterate]
    obtain ⟨μ, hμp, hμω, hμint, hμinv⟩ := theorem_4_1 (fMWI a b) (fMWI_continuous a b)
      (fun t : unitInterval => (t : ℝ)) continuous_subtype_val x id tendsto_id b hy
    refine ⟨μ, hμp, hμω, hμinv, ?_⟩
    -- an affine function on [0,1] is t ↦ O 0 + t (O 1 - O 0)
    have h01 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    have haff : ∀ t ∈ unitInterval, O t = O 0 + t * (O 1 - O 0) := by
      intro t ht
      have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
      have e : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
      have h1 := hcv.2 h01 h11 ht0 ht.1 (by ring)
      have h2 := hcc.2 h01 h11 ht0 ht.1 (by ring)
      rw [e, smul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    have hint : Integrable (fun t : unitInterval => (t : ℝ)) μ := by
      refine Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2
    calc ∫ t, O t ∂μ = ∫ t : unitInterval, (O 0 + (t : ℝ) * (O 1 - O 0)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun t => haff t t.2)
      _ = O 0 + b * (O 1 - O 0) := by
          rw [integral_add (integrable_const _) (hint.mul_const _), integral_mul_const, hμint]
          simp
      _ = O b := (haff b ⟨hb0.le, hb1.le⟩).symm
  · intro μ hμp hμ hμ01
    have hbI : b ∈ unitInterval := ⟨hb0.le, hb1.le⟩
    have hfix : fMWI a b ⟨b, hbI⟩ = ⟨b, hbI⟩ := Subtype.ext (fMW_fixed a b)
    have havg : ∀ᵐ x ∂μ, Tendsto
        (fun m : ℕ => (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, (((fMWI a b)^[k] x : unitInterval) : ℝ))
        atTop (𝓝 ((⟨b, hbI⟩ : unitInterval) : ℝ)) := by
      have := (measure_eq_zero_iff_ae_notMem.1 hμ01)
      filter_upwards [this] with x hx
      simp only [Set.mem_setOf_eq, not_or] at hx
      have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx.1)
      have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx.2
      have := mwu_time_average_tendsto a b ha hb0 hb1 x hx0 hx1
      refine this.congr (fun m => ?_)
      simp [coe_iterate, smul_eq_mul]
    have h42 := theorem_4_2 (E := ℝ) (X := unitInterval) isCompact_Icc (convex_Icc 0 1)
      (fMWI a b) (fMWI_continuous a b) μ hμ ⟨b, hbI⟩ hfix havg
    exact ⟨fun hc => h42.2.1 O hO hc, fun hc => h42.2.2 O hO hc⟩
