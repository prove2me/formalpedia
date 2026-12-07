-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.constant_driver_conditioning_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:30:49.279487+00:00
-- url     : https://prove2.me/submissions/54ed1917-301c-492c-84fe-8aeeda415ea2

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_30.hex_15.Thm_Kyprianou_Ch10_Bridges_exponential_clock_observation_numerator
import Theorems.hex_f3.hex_26.Thm_Kyprianou_Ch10_Bridges_exponential_clock_survival_equals_one_minus_passage_laplace
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct survivalRatio clockObservation clockSurvival
  levyNaturalPast levyAliveLawAt levyDensity conditional)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (hx : 0 < x)
    (hc : ∀ᵐ w ∂X.law (x : ℝ), ∀ s : Time, X.path s w = (x : ℝ))
    (A : Set Ω) (hA : @MeasurableSet Ω (levyNaturalPast X t) A) :
    Tendsto (fun q : Time => survivalRatio X x t q A)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (levyAliveLawAt X x t A)) := by
  let μ := X.law (x : ℝ)
  letI : IsProbabilityMeasure μ := X.probability _
  let τ := Levy.firstStrictNegative X.path
  have hτ := Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX
  have hcoord : Measurable (fun w : Ω => fun s : {s : Time // s ≤ t} => X.path s.1 w) :=
    measurable_pi_lambda _ (fun s => X.coordinate_measurable s.1)
  have hPast : levyNaturalPast X t ≤ (inferInstance : MeasurableSpace Ω) := hcoord.comap_le
  have hAm := hPast A hA
  have htop : ∀ᵐ w ∂μ, τ w = ⊤ := by
    filter_upwards [hc] with w hw
    have hh : {s : Mass | s ≠ ⊤ ∧ X.path s.toNNReal w < 0} = ∅ := by
      ext s
      simp [hw _ ,(show (0 : ℝ) ≤ (x : ℝ) from x.coe_nonneg).not_gt]
    simp [τ,Levy.firstStrictNegative,hh]
  have hDensity : ∀ᵐ w ∂ μ.restrict A, levyDensity X x t w = 1 := by
    filter_upwards [ae_restrict_of_ae htop,ae_restrict_of_ae hc] with w hw hw'
    change Levy.firstStrictNegative X.path w = ⊤ at hw
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    simp [levyDensity,hw,hw',hx']
  have hAlive : levyAliveLawAt X x t A = μ A := by
    rw [(Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable X hX x t).2 A hA,
      lintegral_congr_ae hDensity]
    simp [μ]
  have hDen (q : Time) (hq : 0 < q) : (expClockProduct μ q) (clockSurvival X) = 1 := by
    change (expClockProduct μ q) {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} = 1
    rw [Kyprianou.Ch10.Bridges.exponential_clock_survival_equals_one_minus_passage_laplace μ τ hτ q hq]
    have H : (∫⁻ w, expNegMass q (τ w) ∂μ) = 0 := by
      rw [show (∫⁻ w, expNegMass q (τ w) ∂μ) = ∫⁻ _ : Ω, (0 : Mass) ∂μ from
        lintegral_congr_ae (htop.mono fun w hw => by simp [expNegMass,hw]),lintegral_zero]
    simp [H]
  have hN (q : Time) (hq : 0 < q) :
      (expClockProduct μ q) (clockObservation t A ∩ clockSurvival X) =
        expNegMass q (t : Mass) * μ A := by
    have hS : clockObservation t A ∩ clockSurvival X =
        {p : Ω × ℝ | p.1 ∈ A ∧ (t : ℝ) < p.2 ∧ (Real.toNNReal p.2 : Mass) < τ p.1} := by
      ext p
      simp [clockObservation,clockSurvival,τ,and_assoc]
    have hn : ∀ᵐ w ∂μ.restrict A,
        expNegMass q (t : Mass) - expNegMass q (τ w) = expNegMass q (t : Mass) := by
      filter_upwards [ae_restrict_of_ae htop] with w hw
      rw [hw]
      simp [expNegMass]
    rw [hS,Kyprianou.Ch10.Bridges.exponential_clock_observation_numerator μ τ hτ q t hq A hAm,
      lintegral_congr_ae hn, lintegral_const,Measure.restrict_apply_univ]
  have hEq (q : Time) (hq : 0 < q) : survivalRatio X x t q A =
      ENNReal.ofReal (Real.exp (-((q : ℝ) * (t : ℝ)))) * μ A := by
    unfold survivalRatio conditional
    rw [show X.law (x : ℝ) = μ from rfl, hDen q hq]
    rw [hN q hq]
    simp [expNegMass]
  rw [hAlive]
  have H : Continuous (fun q : Time => ENNReal.ofReal (Real.exp (-((q : ℝ) * (t : ℝ)))) * μ A) :=
    (ENNReal.continuous_mul_const (measure_ne_top μ A)).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
  have hlim := H.continuousAt (x := (0 : Time))
  have hT : Tendsto (fun q : Time => ENNReal.ofReal (Real.exp (-((q : ℝ) * (t : ℝ)))) * μ A)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (μ A)) := by
    simpa using hlim.tendsto.mono_left nhdsWithin_le_nhds
  exact hT.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun q hq => (hEq q hq).symm)
