-- Prove2me | Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
-- name    : Kyprianou_Ch09_ClockCorrectedProps
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T18:43:52.895492+00:00
-- url     : https://prove2.me/theorems/2b98d6a1-8fb5-53cd-9e84-a90da4621d68
-- title:
--   Chapter 9 propositions with a measurable independent exponential horizon
-- statement:
--   The exact Chapter 9 conclusions for McKean (9.2–9.4), Novikov–Shiryaev (9.6), and Exercise 9.1, adding only the almost-everywhere measurability of the independent time. The existing rate-zero infinite-horizon convention is retained.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Chapter 9.

import Mathlib
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

noncomputable def mckeanValueAndThresholdV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : B1.McKeanDomain P ν X q e),
    let m := B1.killedInfimumMoment P ν X e
    0 < m ∧ m ≤ 1 ∧
    ∀ x : ℝ,
      let z := Real.log (K * m)
      let τ := fun ω => B1.firstStrictBelow
        (fun t ξ => x + X t ξ) z ω
      B1.AdmissibleStop F τ ∧
      B1.optionValue P F X (B1.putGain K) q x (fun _ => 0) =
        B1.mckeanPutFormula P ν X e K x ∧
      B1.optionValue P F X (B1.putGain K) q x (fun _ => 0) =
        (∫ ω, B1.stoppedGain X (B1.putGain K) q x
          (fun _ => 0) τ ω ∂P)

noncomputable def spectrallyNegativeMckeanScaleV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ) (ψ : ℝ → ℝ) (W : ℝ → ℝ)
    (φ : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : B1.McKeanDomain P ν X q e)
    (hSN : B1.HasNoPositiveJumps P X)
    (hψ : B1.HasLaplaceExponent P X ψ)
    (hφ : 0 ≤ φ ∧ ψ φ = q ∧
      ∀ θ : ℝ, 0 ≤ θ → ψ θ = q → θ ≤ φ)
    (hW : B1.IsScale ψ q W),
    let W1 := fun y : ℝ => Real.exp (-y) * W y
    let m := B1.killedInfimumMoment P ν X e
    let z := Real.log (K * m)
    (0 < m ∧
      ∀ x : ℝ,
        B1.optionValue P F X (B1.putGain K) q x (fun _ => 0) =
        K * B1.scaleZ q W (x - z) -
        Real.exp x * B1.scaleZ (q - ψ 1) W1 (x - z)) ∧
    (φ ≠ 0 → q ≠ ψ 1 →
       z = Real.log (K * (q * (φ - 1)) / (φ * (q - ψ 1)))) ∧
    (q = ψ 1 → 0 < q → 0 < deriv ψ 1 →
       Real.exp z = K * q / deriv ψ 1)

noncomputable def mckeanContinuousSmoothFitV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q K : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : B1.McKeanDomain P ν X q e),
    let m := B1.killedInfimumMoment P ν X e
    let z := Real.log (K * m)
    let v := fun x : ℝ =>
      B1.optionValue P F X (B1.putGain K) q x (fun _ => 0)
    0 < m ∧ ConvexOn ℝ (Set.Ioi 0) (fun y => v (Real.log y)) ∧
      ContinuousAt v z ∧
      DifferentiableWithinAt ℝ v (Set.Ici z) z ∧
      derivWithin v (Set.Ici z) z =
        -Real.exp z +
          K * ((P.prod ν)
            {pair : Ω × E | B1.pathInfAt X (e pair.2) pair.1 = 0}).toReal ∧
      (B1.SmoothFitAt v z ↔ B1.RegularBelow P X)

noncomputable def novikovShiryaevOptimalStoppingV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e),
    ∃ Q : ℕ → Polynomial ℝ,
      B1.AppellPolynomialFamily (P.prod ν)
        (B1.expMaximum X e) n Q ∧
      ∃ z : ℝ, 0 ≤ z ∧ (Q n).eval z = 0 ∧
        (∀ y : ℝ, 0 ≤ y → (Q n).eval y = 0 → y ≤ z) ∧
        ∀ x : ℝ,
          let τ := fun ω => B1.firstWeakAbove
            (fun t ξ => x + X t ξ) z ω
          B1.AdmissibleStop F τ ∧
          B1.optionValue P F X (B1.powerGain n) q x (fun _ => 0) =
            B1.appellCandidateValue P ν X e (Q n) z x ∧
          B1.optionValue P F X (B1.powerGain n) q x (fun _ => 0) =
            (∫ ω, B1.stoppedGain X (B1.powerGain n) q x
              (fun _ => 0) τ ω ∂P)

noncomputable def exercise9_1_iV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hDomain : B1.Exercise91Domain P ν X q e),
    let m := ∫ pair : Ω × E,
      Real.exp (-B1.pathSupAt X (e pair.2) pair.1) ∂(P.prod ν)
    ∀ a x : ℝ, 0 < a →
      (∫ ω, match B1.firstWeakAbove
         (fun t ξ => x + X t ξ) a ω with
        | ⊤ => (0 : ℝ)
        | (t : ℝ≥0) =>
          Real.exp (-q * (t : ℝ)) *
            (1 - Real.exp (-(x + X t ω))) ∂P) =
      (∫ pair : Ω × E,
        if a ≤ x + B1.pathSupAt X (e pair.2) pair.1 then
          1 - Real.exp
            (-(x + B1.pathSupAt X (e pair.2) pair.1)) / m
        else 0 ∂(P.prod ν))

noncomputable def exercise9_1_iiV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hDomain : B1.Exercise91Domain P ν X q e),
    let m := ∫ pair : Ω × E,
      Real.exp (-B1.pathSupAt X (e pair.2) pair.1) ∂(P.prod ν)
    0 < m ∧ m ≤ 1 ∧
      ∀ x : ℝ,
        let z := -Real.log m
        let τ := fun ω => B1.firstWeakAbove
          (fun t ξ => x + X t ξ) z ω
        B1.AdmissibleStop F τ ∧
        B1.optionValue P F X B1.exercise91Gain q x (fun _ => 0) =
          (∫ ω, B1.stoppedGain X B1.exercise91Gain q x
            (fun _ => 0) τ ω ∂P)

noncomputable def exercise9_1_iiiV2 : Prop :=
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hDomain : B1.Exercise91Domain P ν X q e),
    let m := ∫ pair : Ω × E,
      Real.exp (-B1.pathSupAt X (e pair.2) pair.1) ∂(P.prod ν)
    let z := -Real.log m
    let v := fun x : ℝ =>
      B1.optionValue P F X B1.exercise91Gain q x (fun _ => 0)
    0 < m ∧ ContinuousAt v z ∧
      (B1.SmoothFitAt v z ↔ B1.RegularAbove P X)
    
noncomputable def exercise9_1V2 : Prop :=
  exercise9_1_iV2 ∧ exercise9_1_iiV2 ∧ exercise9_1_iiiV2

end Kyprianou.Ch09


