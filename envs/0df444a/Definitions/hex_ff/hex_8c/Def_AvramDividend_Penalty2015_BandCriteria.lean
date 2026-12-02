-- Prove2me | Definitions.hex_ff.hex_8c.Def_AvramDividend_Penalty2015_BandCriteria
-- name    : AvramDividend_Penalty2015_BandCriteria
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:08:09.347212+00:00
-- url     : https://prove2.me/theorems/ff8c480f-526c-533f-9d4d-479c8275120d
-- title:
--   Band gains and complete monotonicity
-- statement:
--   Define the barrier and impulse gains, the transform for an antitone gain above the upper boundary, and complete monotonicity on the Laplace-transform domain.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Equations (6.2), (9.1) and (9.3).

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The scale-function coefficient in a single band. -/
noncomputable def bandGain (K : ℝ) (W F : ℝ → ℝ) (lower upper : ℝ) : ℝ :=
  if K = 0 then (1 - derivWithin F (Ici upper) upper) / derivWithin W (Ici upper) upper
  else (upper - lower - K - (F upper - F lower)) / (W upper - W lower)

/-- The transform in equation (9.3) for an antitone gain above the upper boundary. -/
noncomputable def antitoneBandTransform (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W G : ℝ → ℝ) (b θ : ℝ) : ℝ :=
  let μ := stieltjesMeasure fun z => -G (max b z)
  Real.exp (θ * b) / θ *
    ∫ z in Ioi b, Real.exp (-θ * z) * derivWithin (exponentialScale L q W θ) (Ici z) z ∂μ

/-- The alternating-derivative definition of complete monotonicity on an open ray. -/
def CompletelyMonotoneAbove (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ f (Ioi c) ∧
    ∀ (n : ℕ) (θ : ℝ), c < θ → 0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n f (Ioi c) θ

end AvramDividend.Penalty2015


