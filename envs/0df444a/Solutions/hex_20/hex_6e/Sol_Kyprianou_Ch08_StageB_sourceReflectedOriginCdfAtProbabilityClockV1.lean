-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceReflectedOriginCdfAtProbabilityClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:39.039355+00:00
-- url     : https://prove2.me/submissions/6d97e9a0-7430-46e7-9bc9-462a096f33e0

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_a8.hex_4e.Thm_Kyprianou_Ch08_StageB_sourceReflectedOriginCdfSqueezeV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_36.hex_4d.Thm_Kyprianou_Ch08_StageB_discountedMean_eq_lastThresholdLIntegralV1
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_61.hex_bf.Thm_Kyprianou_Ch08_StageB_weightedAtomlessThresholdStrictV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q : ℝ) (hq : 0 < q) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∀ g : ℝ≥0 → ℝ≥0∞, Measurable g →
      (∫⁻ t, g t ∂ν) = ENNReal.ofReal q * ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * g t ∂positiveTimeLebesgue)
    (y : ℝ) (hy : 0 ≤ y) :
    (∫⁻ t, P {ω | reflectAtInf D.X 0 t ω ≤ y} ∂ν) =
      ENNReal.ofReal (1 - Real.exp (-Phi ψ q * y)) := by
  obtain ⟨Y,_,hYm,hYc,hYE⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P D.X D.levy
  let τ := tauPlus Y y
  have hτ : Measurable τ :=
    strictUpperClockMeasurableV1 Y hYm (fun ω t => (hYc ω t).1) y
  have hEq : τ =ᵐ[P] tauPlus D.X y := by
    filter_upwards [hYE] with ω hω
    change tauPlus Y y ω = tauPlus D.X y ω
    unfold tauPlus
    congr 1
    ext t
    simp only [mem_ofPred_eq,hω]
  have hLap : (∫ ω, discountedAt q (τ ω) ∂P) = Real.exp (-Phi ψ q * y) := by
    have he : (fun ω => discountedAt q (τ ω)) =ᵐ[P]
        (fun ω => discountedAt q (tauPlus D.X y ω)) :=
      hEq.mono fun ω hω => congrArg (discountedAt q) hω
    rw [integral_congr_ae he]
    exact (sourceUpperPassageTransformV1 Ω P D ψ hψ).2 q hq.le y hy
  let J₁ : Set (ℝ≥0 × Ω) := {p | τ p.2 ≤ (p.1 : WithTop ℝ≥0)}
  let J₂ : Set (ℝ≥0 × Ω) := {p | τ p.2 < (p.1 : WithTop ℝ≥0)}
  have hJ₁ : MeasurableSet J₁ :=
    measurableSet_le (hτ.comp measurable_snd) (WithTop.measurable_coe.comp measurable_fst)
  have hJ₂ : MeasurableSet J₂ :=
    measurableSet_lt (hτ.comp measurable_snd) (WithTop.measurable_coe.comp measurable_fst)
  have hMean := (discountedMean_eq_lastThresholdLIntegralV1 P τ q hq hJ₁).2
  rw [hLap] at hMean
  let w (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  let e := ENNReal.ofReal (Real.exp (-Phi ψ q * y))
  have h₁ : (ν.prod P) J₁ = e := by
    rw [Measure.prod_apply hJ₁,hν _ (measurable_measure_prodMk_left hJ₁)]
    change ENNReal.ofReal q *
      (∫⁻ t : ℝ≥0, w t * P {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∂positiveTimeLebesgue) = e
    rw [← hMean, ← ENNReal.ofReal_mul hq.le]
    congr 1
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']
  haveI : SFinite positiveTimeLebesgue := inferInstanceAs
    (SFinite (((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal))
  haveI : NullSingletonClass positiveTimeLebesgue := positivePhysicalClockAtomlessAndFiniteRestriction.1
  have hw : Measurable w := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  have hStrict := weightedAtomlessThresholdStrictV1 P positiveTimeLebesgue τ hτ w hw
  have h₂ : (ν.prod P) J₂ = e := by
    rw [Measure.prod_apply hJ₂,hν _ (measurable_measure_prodMk_left hJ₂)]
    change ENNReal.ofReal q *
      (∫⁻ t : ℝ≥0, w t * P {ω | τ ω < (t : WithTop ℝ≥0)} ∂positiveTimeLebesgue) = e
    rw [hStrict, ← hMean, ← ENNReal.ofReal_mul hq.le]
    congr 1
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']
  have hInv₁ : (∫⁻ t, P {ω | (t : WithTop ℝ≥0) < tauPlus D.X y ω} ∂ν) = 1-e := by
    rw [← h₁, ← prob_compl_eq_one_sub hJ₁, Measure.prod_apply hJ₁.compl]
    apply lintegral_congr
    intro t
    apply measure_congr
    filter_upwards [hEq] with ω hω
    change ((t : WithTop ℝ≥0) < tauPlus D.X y ω) = (¬ τ ω ≤ (t : WithTop ℝ≥0))
    exact propext (by rw [hω,not_le])
  have hInv₂ : (∫⁻ t, P {ω | (t : WithTop ℝ≥0) ≤ tauPlus D.X y ω} ∂ν) = 1-e := by
    rw [← h₂, ← prob_compl_eq_one_sub hJ₂, Measure.prod_apply hJ₂.compl]
    apply lintegral_congr
    intro t
    apply measure_congr
    filter_upwards [hEq] with ω hω
    change ((t : WithTop ℝ≥0) ≤ tauPlus D.X y ω) = (¬ τ ω < (t : WithTop ℝ≥0))
    exact propext (by rw [hω,not_lt])
  have hLe := lintegral_mono (μ := ν) (fun t => (sourceReflectedOriginCdfSqueezeV1 P D.X D.levy y hy t).1)
  have hGe := lintegral_mono (μ := ν) (fun t => (sourceReflectedOriginCdfSqueezeV1 P D.X D.levy y hy t).2)
  rw [hInv₁] at hLe
  rw [hInv₂] at hGe
  rw [ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  exact le_antisymm hGe hLe
