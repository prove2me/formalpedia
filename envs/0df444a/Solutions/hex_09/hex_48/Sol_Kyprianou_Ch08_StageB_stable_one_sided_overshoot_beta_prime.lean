-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.stable_one_sided_overshoot_beta_prime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:47:47.214481+00:00
-- url     : https://prove2.me/submissions/9a09bcab-6bae-49cf-9b0e-3971761a129f

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_c5.hex_da.Thm_rogozinActualStableDualHeightRenewalPairV1
import Theorems.hex_77.hex_62.Thm_measureWithStablePowerLaplaceHasRenewalDensityV1
import Theorems.hex_d8.hex_c2.Thm_rogozinActualPassageLaplaceFromGammaRenewalV1
import Theorems.hex_0b.hex_eb.Thm_rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_eb.hex_9a.Thm_Kyprianou_Ch06_stablePositiveLaplaceMarginalScaling
import Theorems.hex_65.hex_0a.Thm_Kyprianou_Ch06_stablePositiveMarginalProbability

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (ψ : ℝ → ℂ)
    (hΨ : ∀ (t : ℝ≥0) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * ψ θ))
    (α : ℝ) (hα : 1 < α ∧ α < 2)
    (hStable : ∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ w, Real.exp (β * X t w) ∂P) = Real.exp ((t : ℝ) * β ^ α))
    (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y)
    (hT : Measurable (firstEntranceTime (fun t w => -X t w) 0 (Ioi a)))
    (hY : Measurable (fun w =>
      -X ((firstEntranceTime (fun t w => -X t w) 0 (Ioi a) w).untopD 0) w)) :
    let T := tauMinus (shifted X a) 0
    (P {w | T w ≠ ⊤ ∧ -(a + X ((T w).untopD 0) w) ≤ y}).toReal =
      stableOvershootCDF α (y/a) := by
  let N := fun t w => -X t w
  let T := firstEntranceTime N 0 (Ioi a)
  let Y := fun w => N ((T w).untopD 0) w
  let ρ := 1 / α
  let p := α - 1
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hρ : 0 < ρ ∧ ρ < 1 := ⟨div_pos zero_lt_one hα0,
    (div_lt_one hα0).2 hα.1⟩
  have hp : 0 < p := sub_pos.mpr hα.1
  have hp1 : p < 1 := by dsimp [p]; linarith [hα.2]
  have hpow : α * (1 - ρ) = p := by
    dsimp [ρ, p]
    field_simp
    <;> ring
  have hPos := stablePositiveMarginalProbability P X α hα hX hStable
  have hSc := stablePositiveLaplaceMarginalScaling P X α hα hX hStable
  have hXmeas := hX.1
  have hScP (t : ℝ≥0) (ht : 0 < t) (B : Set ℝ) (hB : MeasurableSet B) :
      P {w | X t w ∈ B} = P {w | ((t : ℝ) ^ (1/α)) * X 1 w ∈ B} := by
    have hh := congrArg (fun (μ : Measure ℝ) => μ B) (hSc t ht)
    have hm : Measurable (fun w => ((t : ℝ) ^ (1/α)) * X 1 w) :=
      measurable_const.mul (hXmeas 1)
    rwa [Measure.map_apply (hXmeas t) hB, Measure.map_apply hm hB] at hh
  let c := P {w | 0 < X 1 w}
  have hStrict (t : ℝ≥0) (ht : 0 < t) : c ≤ P {w | 0 < X t w} := by
    have ht' : 0 < (t : ℝ) ^ (1/α) :=
      Real.rpow_pos_of_pos (by exact_mod_cast ht) _
    have h := hScP t ht (Ioi 0) measurableSet_Ioi
    change P {w | 0 < X t w} = P {w | 0 < ((t : ℝ) ^ (1/α)) * X 1 w} at h
    simp only [mul_pos_iff, ht', true_and, not_lt.mpr ht'.le, false_and, or_false] at h
    exact le_of_eq h.symm
  have hc : 0 < c := by
    by_contra! hh
    have hz : P {w | 0 < X 1 w} = 0 := nonpos_iff_eq_zero.mp hh
    have haen : ∀ᵐ w ∂P, X 1 w ≤ 0 := by
      apply ae_iff.mpr
      simpa only [not_le] using hz
    have mq : ∫ w, Real.exp (1 * X 1 w) ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => Real.exp_nonneg _)
        (integrable_const _) (haen.mono fun w hw => by simpa using Real.exp_le_one_iff.mpr hw)
    have ha1 : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr zero_lt_one
    rw [hStable 1 1 zero_le_one] at mq
    simpa using not_le_of_gt ha1 (by simpa using mq)
  obtain ⟨F, Lu, Ld, Uu, Ud, Cu, Cd, _, hNSub, _, hDown⟩ :=
    rogozinActualStableDualHeightRenewalPairV1 P X hX ψ hΨ α ρ hα0 hρ hScP hPos c hc hStrict
  rw [hpow] at hDown
  rcases hDown with ⟨hLd, hCd, ⟨φ, hφ, hTime⟩, hU, hULap⟩
  have hDens := measureWithStablePowerLaplaceHasRenewalDensityV1 Ud Cd p hCd hp hULap
  have hN : IsRealLevyProcess P N := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hLap := rogozinActualPassageLaplaceFromGammaRenewalV1 P N F Ld hN hLd hNSub
    φ hTime Ud hU a Cd p ha hCd hp hφ hDens hY
  let A := {w | T w ≠ ⊤}
  let ν := (P.restrict A).map Y
  have hh := rogozinGammaTailLaplaceDeterminesBetaPrimeCDFV1 ν p a hp hp1 ha hLap.1 hLap.2 y hy
  have hYm : Measurable Y := hY
  rw [Measure.map_apply hYm measurableSet_Iic, Measure.restrict_apply (hYm measurableSet_Iic)] at hh
  have hEvent : (Y ⁻¹' Iic (a+y)) ∩ A =
      {w | T w ≠ ⊤ ∧ -(a + X ((T w).untopD 0) w) ≤ y} := by
    ext w
    change (- X ((T w).untopD 0) w ≤ a + y ∧ T w ≠ ⊤) ↔
      (T w ≠ ⊤ ∧ -(a+X ((T w).untopD 0) w) ≤ y)
    exact ⟨fun h => ⟨h.2, by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], h.1⟩⟩
  rw [hEvent] at hh
  have hPass : T = tauMinus (shifted X a) 0 := by
    ext w
    unfold T firstEntranceTime tauMinus shifted N
    congr 1
    ext t
    simp only [mem_image, mem_setOf_eq, mem_Ioi, zero_add]
    apply exists_congr
    intro u
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,h3,by linarith⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨h1,by linarith⟩,h2⟩
  rw [hPass] at hh
  dsimp only
  rw [hh, ENNReal.toReal_ofReal]
  · have hz : 0 ≤ y/a := div_nonneg hy ha.le
    unfold stableOvershootCDF rogozinPhi
    rw [if_neg (not_lt.mpr hz), intervalIntegral.integral_of_le hz]
  · have hz : 0 ≤ y/a := div_nonneg hy ha.le
    have hm : 0 ≤ Real.sin (Real.pi * p) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hp.le) (by nlinarith [Real.pi_pos])
    rw [rogozinPhi, if_neg (not_lt.mpr hz)]
    apply mul_nonneg (div_nonneg hm Real.pi_pos.le)
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    exact div_nonneg (Real.rpow_nonneg ht.1.le _) (by linarith [ht.1])
