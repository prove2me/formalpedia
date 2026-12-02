-- Prove2me | Definitions.hex_a9.hex_91.Def_AvramDividend_Penalty2015_DividendControls
-- name    : AvramDividend_Penalty2015_DividendControls
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:08:41.626367+00:00
-- url     : https://prove2.me/theorems/a991c6cc-1ec1-5631-8a09-23f18d9a72ec
-- title:
--   Right-continuous dividend controls and intervention costs
-- statement:
--   Define the controlled reserve, strict ruin, the physical admissibility constraints, intervention counting and the net cash on a selected time interval. The single-band policy reflects at the upper boundary for zero cost and pays repeated impulses for positive cost.
--
--   The premium-rate cap applies to the bounded-variation surplus. This corrects the literal small-jump-only condition in (1.7), which would otherwise exclude singular Brownian reflection.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Equations (1.6), (1.7), (1.11), (2.3) and Section 6.

import Definitions.hex_ff.hex_8c.Def_AvramDividend_Penalty2015_BandCriteria

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical
open scoped _root_.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A cumulative right-continuous dividend path with a zero pre-time-zero balance. -/
def IsDividendProcess (𝓕 : Filtration ℝ≥0 mΩ) (D : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted 𝓕 D ∧ (∀ ω, Monotone (fun t => D t ω)) ∧
    (∀ ω, 0 ≤ D 0 ω) ∧
    ∀ ω t, ContinuousWithinAt (fun s => D s ω) (Ici t) t

/-- The left balance is zero before time zero and the supremum of earlier balances thereafter. -/
noncomputable def leftDividend (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then 0 else ⨆ s : Iio t, D s.1 ω

/-- The dividend jump, with the whole initial payment counted as the jump at zero. -/
noncomputable def dividendJump (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  D t ω - leftDividend D t ω

/-- The controlled reserve under cumulative dividends D. -/
def controlledSurplus (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  surplus L x t ω - D t ω

/-- Strict ruin is the first time the controlled reserve is negative. -/
noncomputable def strictRuin (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0∞ :=
  entranceTime (controlledSurplus L x D) (Iio 0)

/-- Dividend intervention times up to a finite calendar time. -/
def interventions (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : Set ℝ≥0 :=
  {s | s ≤ t ∧ 0 < dividendJump D s ω}

/-- Local finiteness ensures an intervention count gives a Stieltjes measure. -/
def LocallyFiniteInterventions (D : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t ω, (interventions D t ω).Finite

/-- The positive-cost control is purely a sum of its intervention jumps. -/
def IsPureImpulseProcess (D : ℝ≥0 → Ω → ℝ) : Prop :=
  LocallyFiniteInterventions D ∧
    ∀ t ω, Summable (fun s : interventions D t ω => dividendJump D s.1 ω) ∧
      D t ω = ∑' s : interventions D t ω, dividendJump D s.1 ω

/-- The continuous component of D, formed by removing its jumps including time zero. -/
noncomputable def continuousDividend (D : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  D t ω - ∑' s : interventions D t ω, dividendJump D s.1 ω

/-- The paper's premium rate when the small jumps have integrable variation. -/
noncomputable def premiumRate (L : SpectrallyNegativeLevy P 𝓕) : ℝ :=
  (∫ ω, L.X 1 ω ∂P) + ∫ z in Iio (0 : ℝ), -z ∂L.ν

/-- The path admissibility conditions (1.7). -/
def HasAdmissibleDividendPaths (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) : Prop :=
  IsDividendProcess 𝓕 D ∧
  ∀ (ω : Ω) (t : ℝ≥0), (t : ℝ≥0∞) ≤ strictRuin L x D ω →
    dividendJump D t ω ≤ max 0 (surplus L x t ω - leftDividend D t ω) ∧
    (L.BoundedVariation →
      ∀ u : ℝ≥0, u < t →
        continuousDividend D t ω - continuousDividend D u ω ≤
          premiumRate L * ((t : ℝ) - (u : ℝ)))

/-- The Stieltjes measure counting individual positive payments. -/
noncomputable def interventionMeasure (D : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  regulatorMeasure (fun t ξ => ((interventions D t ξ).ncard : ℝ)) ω

/-- Real discounted receipts and charges on the selected payment interval. -/
noncomputable def netCashOn (q K : ℝ) (D : ℝ≥0 → Ω → ℝ) (I : Set ℝ) (ω : Ω) : ℝ :=
  (∫ t in I, Real.exp (-q * t) ∂regulatorMeasure D ω) -
    if K = 0 then 0 else K * (∫ t in I, Real.exp (-q * t) ∂interventionMeasure D ω)

/-- A single-band strategy with a strict positive separation between impulse levels. -/
noncomputable def impulseBandDividends (X : ℝ≥0 → Ω → ℝ) (x lower upper : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let initial := if upper ≤ x then x - lower else 0
  let gap := upper - lower
  let hit := fun n : ℕ => entranceTime X (Ici (upper + initial + (n : ℝ) * gap)) ω
  initial + gap * ({n : ℕ | hit n ≤ (t : ℝ≥0∞)} : Set ℕ).ncard

/-- The dividend process for reflection or repeated impulses, according to the cost. -/
noncomputable def singleBandDividends (L : SpectrallyNegativeLevy P 𝓕)
    (K x lower upper : ℝ) : ℝ≥0 → Ω → ℝ :=
  if K = 0 then upperRegulator (surplus L x) upper
  else impulseBandDividends (surplus L x) x lower upper

end AvramDividend.Penalty2015


