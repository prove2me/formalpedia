-- Prove2me | solution 1 for Noba2018.Periodic.finite_horizon_verification_smooth_hjb_budget_of_observation_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T01:38:56.645487+00:00
-- url     : https://prove2.me/submissions/04adedd0-fb4e-47d2-93d1-8546ddd334eb

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e3.hex_04.Thm_Noba2018_Periodic_remove_upper_cap_from_closed_stopped_budget
import Theorems.hex_a3.hex_6b.Thm_Noba2018_Periodic_periodic_reserve_cadlag
import Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
import Theorems.hex_0a.hex_a8.Thm_Noba2018_Periodic_finite_horizon_verification_smooth_hjb_localized
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_2b.hex_42.Thm_Noba2018_Periodic_policy_paid_adapted

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

private theorem finite_horizon_budget_at_zero_noba12
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (f : ℝ → ℝ) :
    (∫⁻ ω, (∑' n, if T n ω ≤ 0 ∧
          (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
        (if (0 : ℝ≥0∞) < ruin L x T a ω then
          ENNReal.ofReal (Real.exp (-q*((0 : ℝ≥0) : ℝ))*f (reserve L x T a 0 ω))
         else 0) ∂P) ≤ ENNReal.ofReal (f x) := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hp (ω : Ω) (n : ℕ) : 0 < T n ω :=
    (hT.2.2.1 ω).1.trans_le ((hT.2.2.1 ω).2.1.monotone (Nat.zero_le n))
  refine (lintegral_mono (g := fun _ : Ω => ENNReal.ofReal (f x)) ?_).trans ?_
  · intro ω
    have hRes : reserve L x T a 0 ω = x := by
      simp only [reserve, riskProcess, L.X_zero, add_zero, paid,
        if_neg (not_le_of_gt (hp ω _)), tsum_zero, sub_zero]
    have hCash : (∑' n, if T n ω ≤ 0 ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) = 0 := by
      have hh (n : ℕ) : ¬ (T n ω ≤ 0 ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω) :=
        fun h => (not_le_of_gt (hp ω n)) h.1
      simp only [if_neg (hh _), tsum_zero]
    dsimp only
    rw [hCash, zero_add, hRes]
    split <;> simp
  · simp


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hClockCont : ∀ᵐ ω ∂P, ∀ n, ContinuousAt (L.X · ω) (T n ω))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hnonneg : ∀ x, 0 ≤ g x)
    (hleft : ∃ a > 0, ∀ y ≤ -a, g y = 0)
    (hHJB : ∀ x ≥ 0, L.GeneratorIntegrable g x ∧ discountedGenerator L q g x + r*intervention g x ≤ 0) :
    ∀ x ≥ 0, ∀ a' : ℕ → Ω → ℝ, IsPolicy L x T a' →
      ∀ t : ℝ≥0,
        (∫⁻ ω, (∑' n, if T n ω ≤ t ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a' ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a' n ω) else 0) +
          (if (t : ℝ≥0∞) < ruin L x T a' ω then
            ENNReal.ofReal (Real.exp (-q*(t : ℝ))*g (reserve L x T a' t ω)) else 0) ∂P) ≤
          ENNReal.ofReal (g x) := by
  intro x hx a' ha' t
  by_cases ht : t = 0
  · subst ht
    exact finite_horizon_budget_at_zero_noba12 L q r x T hT a' g
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    obtain ⟨a, haPos, hleft'⟩ := hleft
    letI : 𝓕.IsRightContinuous := hL.2.1
    have hObs := observation_measurability L hL r T hT
    have hpAdapt := policy_paid_adapted L hL x T a' ha' hObs.2.1
    have hUAdapt : Adapted 𝓕 (reserve L x T a') :=
      fun s => (measurable_const.add (L.adapted s)).sub (hpAdapt s)
    have hCad := periodic_reserve_cadlag L r x T hT a'
    have hUj := (periodic_reserve_joint_and_available_measurable L x T hT.2.1 a' ha'.1 hObs.1).1
    have hUmeas : ∀ s, Measurable (reserve L x T a' s) :=
      fun s => hUj.comp (measurable_const.prodMk measurable_id)
    have hτ : IsStoppingTime 𝓕 (ruin L x T a') :=
      strict_ruin_stopping_time_of_adapted 𝓕 _ hUAdapt hCad.1
    have hσ : ∀ R : ℝ, IsStoppingTime 𝓕
        (fun ω => ⨅ (s : ℝ≥0) (_ : R < reserve L x T a' s ω), (s : ℝ≥0∞)) :=
      fun R => strict_upper_exit_stopping_time_of_adapted 𝓕 _ hUAdapt hCad.1 R
    have hlimited := fun R (hRlt : x < R) =>
      finite_horizon_verification_smooth_hjb_localized L hL q r x R hq.le hx hRlt
        T hT hClockCont a' ha' t htpos g hg hnonneg a haPos hleft'
        (fun z hz => (hHJB z hz).2)
    have key := remove_upper_cap_from_closed_stopped_budget (reserve L x T a')
      hUmeas hCad.1 (fun ω s hs => ⟨_, hCad.2 ω s hs⟩) T hT.2.1 a' ha'.1
      (ruin L x T a') hτ t x q g hg.continuous.measurable hσ hlimited
    exact key
