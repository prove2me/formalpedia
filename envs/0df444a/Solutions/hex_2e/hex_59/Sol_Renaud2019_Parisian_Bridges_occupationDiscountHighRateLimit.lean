-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationDiscountHighRateLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:52:38.494095+00:00
-- url     : https://prove2.me/submissions/61b7b5c5-0037-4472-aa52-5088450d6908

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem solution {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Ω → Measure T) (A B : Ω → T → ℝ)
    (hA : ∀ ω t, 0 ≤ A ω t)
    (hmA : ∀ ω, Measurable (A ω)) (hmB : ∀ ω, Measurable (B ω))
    (hm : ∀ (p : ℝ), AEMeasurable (fun ω =>
      ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω) P)
    (hfin : (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (B ω t)) ∂ν ω ∂P) ≠ ⊤) :
    Tendsto (fun p : ℝ => ∫⁻ ω, ∫⁻ t,
      ENNReal.ofReal (Real.exp (B ω t-p*A ω t)) ∂ν ω ∂P)
      atTop (𝓝 (∫⁻ ω, ∫⁻ t,
        (if A ω t = 0 then ENNReal.ofReal (Real.exp (B ω t)) else 0) ∂ν ω ∂P)) := by
  let F (p : ℝ) (ω : Ω) (t : T) := ENNReal.ofReal (Real.exp (B ω t-p*A ω t))
  let J (p : ℝ) (ω : Ω) := ∫⁻ t, F p ω t ∂ν ω
  let G (ω : Ω) (t : T) := if A ω t = 0 then F 0 ω t else 0
  have hz : (∫⁻ ω, J 0 ω ∂P) ≠ ⊤ := by simpa [J, F] using hfin
  have hmf : ∀ p : ℝ, AEMeasurable (J p) P := hm
  have hle (p : ℝ) (hp : 0 ≤ p) (ω : Ω) (t : T) : F p ω t ≤ F 0 ω t := by
    dsimp [F]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hp (hA ω t)) _))
  have hflim (ω : Ω) (t : T) : Tendsto (fun p => F p ω t) atTop (𝓝 (G ω t)) := by
    by_cases h : A ω t = 0
    · simp [G, F, h]
    · have hpos : 0 < A ω t := lt_of_le_of_ne (hA ω t) (Ne.symm h)
      have hbot : Tendsto (fun p : ℝ => B ω t-p*A ω t) atTop atBot := by
        apply tendsto_atBot.2
        intro a
        filter_upwards [eventually_ge_atTop ((B ω t-a)/A ω t)] with p hp
        have hh := (div_le_iff₀ hpos).1 hp
        linarith
      have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp hbot)
      simpa [F, G, h, Function.comp_def] using hh
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun p => J p ω) atTop (𝓝 (∫⁻ t, G ω t ∂ν ω)) := by
    filter_upwards [ae_lt_top' (hmf 0) hz] with ω hω
    apply tendsto_lintegral_filter_of_dominated_convergence (F 0 ω)
    · apply Eventually.of_forall
      intro p
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((hmB ω).sub ((hmA ω).const_mul p)))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      exact Eventually.of_forall (hle p hp ω)
    · exact hω.ne
    · exact Eventually.of_forall (hflim ω)
  have hbound : ∀ᶠ p : ℝ in atTop, ∀ᵐ ω ∂P, J p ω ≤ J 0 ω := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
    exact Eventually.of_forall (fun ω => lintegral_mono (hle p hp ω))
  have res := tendsto_lintegral_filter_of_dominated_convergence'
    (J 0) (Eventually.of_forall hmf) hbound hz hlim
  simpa only [J, F, G, zero_mul, sub_zero] using res
