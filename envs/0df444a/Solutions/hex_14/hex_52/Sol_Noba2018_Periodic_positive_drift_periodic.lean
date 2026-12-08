-- Prove2me | solution 1 for Noba2018.Periodic.positive_drift_periodic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:40.862834+00:00
-- url     : https://prove2.me/submissions/5119e4fd-d2c0-4713-959b-adaef6d8f948

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_9d.hex_98.Thm_Noba2018_Periodic_deterministicDriftRoot
import Theorems.hex_87.hex_dc.Thm_Noba2018_Periodic_driftZeroBarrier
import Theorems.hex_ff.hex_e8.Thm_Noba2018_Periodic_deterministicProfile
import Theorems.hex_1d.hex_8d.Thm_Noba2018_Periodic_deterministicPeriodicOptimality
import Theorems.hex_8e.hex_a1.Thm_Noba2018_Periodic_deterministicPeriodicValue
import Theorems.hex_8a.hex_ad.Thm_Noba2018_Periodic_Bridges_positiveDriftScaleExplicit
import Theorems.hex_51.hex_da.Thm_Noba2018_Periodic_Bridges_zeroJumpDeterministicPath
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_7c.hex_74.Thm_Noba2018_Periodic_first_observation_hasLaw
import Theorems.hex_c1.hex_dd.Thm_Noba2018_Periodic_observation_measurability_of_clock
import Theorems.hex_33.hex_c1.Thm_Noba2018_Periodic_barrier_construction_of_no_common_jumps

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hF : 𝓕.IsRightContinuous)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (V : ℝ → ℝ) (hV : IsScaleFunction L (q+r) V) :
    candidate L q r W = 0 ∧
    ∀ x ≥ 0,
      IsPolicy L x T (barrierPayments L x 0 T) ∧
      actualBarrier L q x 0 T = optimalValue L q x T ∧
      optimalValue L q x T = ENNReal.ofReal (r/(q+r)*(x+L.c/q)) ∧
      profile L q r W V 0 x = r/(q+r)*(x+L.c/q) := by
  have hr := hT.1
  obtain ⟨hθ,hroot⟩ := deterministicDriftRoot L (q+r) (add_pos hq hr) hc hσ hν
  have hW' (x : ℝ) (hx : 0 ≤ x) : W x = Real.exp ((q/L.c)*x)/L.c := by
    calc
      W x = Real.exp (q*x/L.c)/L.c := by
        simpa [not_lt.mpr hx] using Bridges.positiveDriftScaleExplicit L hc hσ hν q hq W hW x
      _ = _ := by congr 2; ring
  have hV' (x : ℝ) (hx : 0 ≤ x) : V x = Real.exp (((q+r)/L.c)*x)/L.c := by
    calc
      V x = Real.exp ((q+r)*x/L.c)/L.c := by
        simpa [not_lt.mpr hx] using
          Bridges.positiveDriftScaleExplicit L hc hσ hν (q+r) (add_pos hq hr) V hV x
      _ = _ := by congr 2; ring
  have hPath := Bridges.zeroJumpDeterministicPath L hν hσ
  have hCont : ∀ᵐ ω ∂P, ∀ n : ℕ, ContinuousAt (fun t : ℝ≥0 => L.X t ω) (T n ω) := by
    filter_upwards [hPath] with ω hw
    intro n
    rw [funext hw]
    exact (continuous_const.mul NNReal.continuous_coe).continuousAt
  have hCount (ω : Ω) (n : ℕ) (t : ℝ≥0) : T n ω ≤ t ↔ n < count T t ω :=
    (count_path_geometry T ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2).1 n t
  have hObs := observation_measurability_of_clock L r T hT
  have hFirst := first_observation_hasLaw L r T hT
  have hb := driftZeroBarrier L q r hq hr hc W hW' hθ hroot
  have hprof := deterministicProfile L q r hq hr hc W V hW' hV' hθ
  refine ⟨hb,?_⟩
  intro x hx
  have hAdm := (barrier_construction_of_no_common_jumps L r T hT hCont
    hObs.2.1 hObs.2.2 x 0 le_rfl).1
  have hOpt := deterministicPeriodicOptimality L T r q x hT hq hx hc.le hCount hPath hAdm
  have hVal := deterministicPeriodicValue L T r q x hT hq hx hc.le hCount hPath hFirst
  exact ⟨hAdm,hOpt,hOpt.symm.trans hVal,hprof x hx⟩
