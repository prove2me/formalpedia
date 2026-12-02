-- Prove2me | Definitions.hex_ae.hex_56.Def_AvramDividend_Penalty2015_RuinValues
-- name    : AvramDividend_Penalty2015_RuinValues
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:09:28.431816+00:00
-- url     : https://prove2.me/theorems/ae5670d9-a7ac-5283-8220-7a7195ef5907
-- title:
--   Stopped dividend cash and the value function
-- statement:
--   Define discounted policy and continuation values with the ruin-payment endpoint as an explicit parameter, including the distinct payoff when a first impulse ends the policy at zero.
--
--   The corrected objective counts funded interventions through the strict-ruin clock. The terminal payoff is the prescribed penalty at actual ruin, including when the reserve at the infimum is zero. The half-open convention remains available for comparison.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Sections 2, 3 and 6.

import Definitions.hex_a9.hex_91.Def_AvramDividend_Penalty2015_DividendControls

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The two possible treatments of a dividend paid at the strict-ruin clock. -/
inductive RuinPayment where
  | before
  | through

/-- Dates at which cashflows are counted under the chosen ruin convention. -/
def paymentTimes (endpoint : RuinPayment) (τ : ℝ≥0∞) : Set ℝ :=
  match endpoint with
  | .before => {t | 0 ≤ t ∧ ENNReal.ofReal t < τ}
  | .through => {t | 0 ≤ t ∧ ENNReal.ofReal t ≤ τ}

/-- The admissible policy class with finite expected discounted receipts and charges. -/
def IsPolicy (L : SpectrallyNegativeLevy P 𝓕) (q K x : ℝ) (D : ℝ≥0 → Ω → ℝ) : Prop :=
  HasAdmissibleDividendPaths L x D ∧
    (0 < K → IsPureImpulseProcess D ∧
      ∀ ω (t : ℝ≥0), 0 < dividendJump D t ω → K ≤ dividendJump D t ω) ∧
    Integrable (stoppedRegulator q D (strictRuin L x D)) P ∧
    (0 < K → Integrable
      (fun ω => ∫ t in paymentTimes .through (strictRuin L x D ω),
        Real.exp (-q * t) ∂interventionMeasure D ω) P)

/-- The discounted expected cash and terminal payoff of a policy. -/
noncomputable def policyValue (L : SpectrallyNegativeLevy P 𝓕)
    (endpoint : RuinPayment) (q K x : ℝ) (w : ℝ → ℝ) (D : ℝ≥0 → Ω → ℝ) : ℝ :=
  let U := controlledSurplus L x D
  let τ := strictRuin L x D
  ∫ ω, (discountedPayoff q U w τ ω + netCashOn q K D (paymentTimes endpoint (τ ω)) ω) ∂P

/-- The value function, including its penalty extension on the negative half-line. -/
noncomputable def optimalValue (L : SpectrallyNegativeLevy P 𝓕)
    (endpoint : RuinPayment) (q K : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then w x else
    sSup {r : ℝ | ∃ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D ∧
      r = policyValue L endpoint q K x w D}

/-- The continuation payoff and discounted cash stopped at a stopping horizon or ruin. -/
noncomputable def continuationCash (L : SpectrallyNegativeLevy P 𝓕)
    (endpoint : RuinPayment) (q K x : ℝ) (w g : ℝ → ℝ) (D : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  let U := controlledSurplus L x D
  let τ := strictRuin L x D
  let stopped := fun ξ => min (T ξ) (τ ξ)
  discountedPayoff q U (if T ω < τ ω then g else w) stopped ω +
    netCashOn q K D
      (paymentTimes endpoint (τ ω) ∩ paymentTimes .through (T ω)) ω

/-- The continuation cash process under deterministic stopping horizons. -/
noncomputable def controlledValueProcess (L : SpectrallyNegativeLevy P 𝓕)
    (endpoint : RuinPayment) (q K x : ℝ) (w g : ℝ → ℝ) (D : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) : Ω → ℝ :=
  continuationCash L endpoint q K x w g D (fun _ => (t : ℝ≥0∞))

/-- The single-band value formula with the fee included in the band gain. -/
noncomputable def bandProfile (K : ℝ) (W F w : ℝ → ℝ) (lower upper x : ℝ) : ℝ :=
  let y := min x upper
  if x < 0 then w x else
    max 0 (x - upper) + F y + W y * bandGain K W F lower upper

/-- The one-exit policy when the first impulse triggers immediate strict ruin at zero. -/
noncomputable def ruinOnImpulseProfile
    (W F w : ℝ → ℝ) (upper x : ℝ) : ℝ :=
  let y := min x upper
  if x < 0 then w x else F y + W y * ((w 0 - F upper) / W upper)

end AvramDividend.Penalty2015


