-- Prove2me | solution 1 for stableProcessPositiveJumpIntensityDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:08:42.898642+00:00
-- url     : https://prove2.me/submissions/44c8ba92-77c1-4baa-bace-60abcd96f9a7

import Theorems.hex_50.hex_3f.Thm_stableMarginalScalingGivesExponentHomogeneityV1
import Theorems.hex_8a.hex_83.Thm_homogeneousLevyTripletExponentScalesJumpMeasureV1
import Theorems.hex_d1.hex_bf.Thm_positiveDilationHomogeneityGivesPowerIntensityDensityV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stableLevyIntegrandMinV1 (z : ℝ) :
    levyIntegrand z = ENNReal.ofReal (min 1 (z^2)) := by
  unfold levyIntegrand
  by_cases h : z^2 ≤ 1
  · rw [min_eq_right (ENNReal.ofReal_le_one.mpr h),min_eq_right h]
  · have h' := le_of_not_ge h
    rw [min_eq_left (ENNReal.one_le_ofReal.mpr h'),min_eq_left h',ENNReal.ofReal_one]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ2 : NNReal) (Pi : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hPi : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 Pi)
    (α : ℝ) (hα : 0 < α) (hPos : 0 < Pi (Ioi 0))
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/α)) * X 1 w ∈ B}) :
    ∃ C : ℝ, 0 < C ∧ Pi.restrict (Ioi 0) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun z : ℝ =>
        ENNReal.ofReal (C*z^(-α-1))) := by
  have hν : ProbabilityTheory.IsLevyMeasure Pi :=
    ⟨hPi.1, by simpa only [stableLevyIntegrandMinV1] using hPi.2.1⟩
  let η : ProbabilityTheory.LevyTriplet := ⟨σ2,b,Pi,hν⟩
  have hKernel (θ : ℝ) : ProbabilityTheory.levyExponentIntegrand θ = fun x : ℝ =>
      Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
       (if |x| < 1 then Complex.I * (↑(θ*x):ℂ) else 0) := by
    funext z
    unfold ProbabilityTheory.levyExponentIntegrand ProbabilityTheory.levyTruncation
    push_cast
    split_ifs <;> (try simp only [Complex.ofReal_zero,mul_zero]) <;> ring
  have hInt (θ : ℝ) : Integrable (ProbabilityTheory.levyExponentIntegrand θ) η.jumpMeasure := by
    change Integrable (ProbabilityTheory.levyExponentIntegrand θ) Pi
    rw [hKernel]
    exact hPi.2.2.1 θ
  have hChar (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * (↑(θ*X t w):ℂ)) ∂P) =
        Complex.exp (((t:ℝ):ℂ)*η.exponent θ) := by
    rw [hPi.2.2.2 t θ]
    congr 1
    unfold ProbabilityTheory.LevyTriplet.exponent
    dsimp only [η]
    rw [hKernel]
    push_cast
    ring
  have hScale : ∀ r : ℝ, 0 < r →
      Measure.map (fun z : ℝ => r*z) Pi = ENNReal.ofReal (r^α) • Pi :=
    homogeneousLevyTripletExponentScalesJumpMeasureV1 η α hInt
      (stableMarginalScalingGivesExponentHomogeneityV1 P X α hα hX.1 η.exponent hChar hStable)
  have hFinite (v : ℝ) (hv : 0 < v) : Pi (Ioi v) < ⊤ := by
    let c := ENNReal.ofReal (min 1 (v^2))
    have hc : 0 < c := ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_pos hv))
    have hBound (z : ℝ) :
        (Ioi v).indicator (fun _ => c) z ≤ ProbabilityTheory.levyIntegrand z := by
      by_cases hz : z ∈ Ioi v
      · rw [Set.indicator_of_mem hz,stableLevyIntegrandMinV1]
        exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (pow_le_pow_left₀ hv.le (le_of_lt hz) 2))
      · simp [Set.indicator_of_notMem hz]
    have he : c * Pi (Ioi v) ≤ ∫⁻ z, ProbabilityTheory.levyIntegrand z ∂Pi := by
      simpa only [lintegral_indicator measurableSet_Ioi,lintegral_const,Measure.restrict_apply_univ]
        using lintegral_mono (μ := Pi) hBound
    by_contra! ho
    rw [top_le_iff.mp ho,ENNReal.mul_top hc.ne'] at he
    exact hν.2.ne (top_le_iff.mp he)
  exact positiveDilationHomogeneityGivesPowerIntensityDensityV1 Pi α hα hFinite hPos hScale
