-- Prove2me | Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
-- name    : Kyprianou_Ch08_SupImpulseRenewalCore
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T13:05:49.50394+00:00
-- url     : https://prove2.me/theorems/a8dd9d14-950c-5cb6-bfca-751022bdce7f
-- title:
--   Strict exit rewards and renewal over paid dividend levels
-- statement:
--   Define the tilted lower-exit reward and the upper-exit discount of a single cycle, and give separately the scale formula for that cycle and the distributional renewal over consecutive cycles of one impulse cap.
-- source:
--   Kyprianou (2006), Theorem 8.10(i), supporting impulse approximation.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- Pay the strict lower-exit payoff before the unreflected upper exit, with
the exponential applied to the actual surplus at lower exit. -/
noncomputable def strictDownTiltedCyclePayoff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (q θ r b : ℝ) (ω : Ω) : ℝ :=
  let Y := shifted X r
  let τ := tauMinus Y 0 ω
  if τ < tauPlus Y b ω then
    match τ with
    | ⊤ => 0
    | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + θ * Y t ω)
  else 0

/-- Continuation discount payable on a successful upper exit first. -/
noncomputable def strictUpperCycleDiscount {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (q r b : ℝ) (ω : Ω) : ℝ :=
  let Y := shifted X r
  let τ := tauPlus Y b ω
  if τ < tauMinus Y 0 ω then discountedAt q τ else 0

/-- One-cycle tilted exit on the original source, without the AKP
bounded-variation absolute-continuity restriction. -/
def StrictTwoSidedTiltedDownObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ (q θ r b : ℝ), 0 ≤ q → 0 < b → 0 ≤ r → r ≤ b →
      Integrable (fun w => Real.exp (θ * D.X 1 w)) P →
      let G := generalisedZ (q - ψ θ) θ (W q)
      Integrable (strictDownTiltedCyclePayoff D.X q θ r b) P ∧
      (∫ ω, strictDownTiltedCyclePayoff D.X q θ r b ω ∂P) =
        G r - (W q r / W q b) * G b

/-- The actual stopped policy's payoff splits into the first cycle's failure
and the subsequent geometrically restarted failures. This assertion is
entirely probabilistic: it uses first-cycle rewards directly, not scale functions.
The at-discount-zero non-return edge belongs here: if the continuation
factor is one, the repeated-cycle lower reward is zero. -/
def SupImpulseStoppedCyclesObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q θ x a ε : ℝ),
    0 ≤ q → 0 < a → 0 ≤ x → x ≤ a → 0 < ε →
    let r := a - x
    let b := a + ε
    let p₀ := ∫⁻ ω, ENNReal.ofReal (strictUpperCycleDiscount D.X q r b ω) ∂P
    let p := ∫⁻ ω, ENNReal.ofReal (strictUpperCycleDiscount D.X q a b ω) ∂P
    let d₀ := ∫⁻ ω, ENNReal.ofReal (strictDownTiltedCyclePayoff D.X q θ r b ω) ∂P
    let d := ∫⁻ ω, ENNReal.ofReal (strictDownTiltedCyclePayoff D.X q θ a b ω) ∂P
    Integrable (strictUpperCycleDiscount D.X q r b) P ∧
    Integrable (strictUpperCycleDiscount D.X q a b) P ∧
    AEMeasurable (supImpulsePayoff D.X q θ x a ε) P ∧
    (p < 1 ∨ d = 0) ∧
    (∫⁻ ω, ENNReal.ofReal (supImpulsePayoff D.X q θ x a ε ω) ∂P) =
      ENNReal.ofReal (Real.exp (-θ * a)) * (d₀ + p₀ * ((1 - p)⁻¹ * d))

end Kyprianou.Ch08.StageB


