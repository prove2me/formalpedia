-- Prove2me | Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
-- name    : AvramDividend_Penalty2015_ControlledVerification
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-01T19:09:58.037406+00:00
-- url     : https://prove2.me/theorems/f65e4bc2-dcce-5e2b-aa85-92249260de2b
-- title:
--   Stochastic subsolutions and controlled supersolutions
-- statement:
--   Define the no-dividend region, the stochastic HJB solution, the controlled value stopped on interval exit, and its required boundary comparison.
--
--   When the strict continuation region does not accumulate at zero, the zero-fee subsolution is bounded by the actual zero-reflection payoff. A controlled supersolution also bounds the expected post-intervention value at time zero.
--
--   The comparison class requires an actual admissible policy whose discounted continuation process is a uniformly integrable submartingale with initial expectation at least the candidate. This independently specified condition is needed because a local subsolution alone may have an isolated continuation point at an upward discontinuity.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Definitions 4.1 and 4.6.

import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification
import Definitions.hex_ae.hex_56.Def_AvramDividend_Penalty2015_RuinValues

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The strict intervention-gradient region in equation (4.2). -/
def noDividendRegion (K : ℝ) (g : ℝ → ℝ) : Set ℝ :=
  {x | 0 < x ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ y : ℝ, 0 < y → y < x → (1 + ε) * y ≤ g x - g (x - y) + K}

/-- The stochastic subsolution condition on intervals inside the no-dividend region. -/
def IsStochasticSubsolution (L : SpectrallyNegativeLevy P 𝓕) (q K : ℝ)
    (w g : ℝ → ℝ) : Prop :=
  IsHJBCandidate L w g ∧
    (K = 0 → (0 : ℝ) ∉ closure (noDividendRegion K g) →
      g 0 ≤ zeroBarrierValue L q w) ∧
    ∀ I : Set ℝ, IsClosed I → OrdConnected I → I ⊆ noDividendRegion K g →
      ∀ x ∈ I, Submartingale (localProcess L q x g I) 𝓕 P ∧
        UniformIntegrable (localProcess L q x g I) 1 P

/-- The solution of the stochastic HJB equation in Definition 4.1. -/
def IsStochasticSolution (L : SpectrallyNegativeLevy P 𝓕) (q K : ℝ)
    (w g : ℝ → ℝ) : Prop :=
  IsLocalSupersolution L q K w g (Ici 0) ∧ IsStochasticSubsolution L q K w g

/-- The stochastic verification process stopped on exit of the controlled reserve. -/
noncomputable def controlledLocalProcess (L : SpectrallyNegativeLevy P 𝓕)
    (endpoint : RuinPayment) (q K x : ℝ) (w g : ℝ → ℝ)
    (D : ℝ≥0 → Ω → ℝ) (I : Set ℝ) (t : ℝ≥0) : Ω → ℝ :=
  continuationCash L endpoint q K x w g D
    (fun ω => min (t : ℝ≥0∞) (exitTime (controlledSurplus L x D) I ω))

/-- The dominance boundary condition in Definition 4.6. -/
def DominatesBoundary (L : SpectrallyNegativeLevy P 𝓕)
    (I : Set ℝ) (v g : ℝ → ℝ) : Prop :=
  (∀ x < sInf I, v x ≤ g x) ∧ (BddAbove I → v (sSup I) ≤ g (sSup I)) ∧
    (¬ L.BoundedVariation → v (sInf I) ≤ g (sInf I))

/-- A controlled supersolution on the given closed interval. -/
def IsControlledSupersolution (L : SpectrallyNegativeLevy P 𝓕)
    (endpoint : RuinPayment) (q K : ℝ) (w g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  Measurable g ∧ DominatesBoundary L I (optimalValue L endpoint q K w) g ∧
    ∀ x ∈ I, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      (∫ ω, controlledLocalProcess L endpoint q K x w g D I 0 ω ∂P) ≤ g x ∧
      Supermartingale (controlledLocalProcess L endpoint q K x w g D I) 𝓕 P ∧
      UniformIntegrable (controlledLocalProcess L endpoint q K x w g D I) 1 P

/-- A stochastic subsolution with an actual admissible submartingale policy.
The initial bound is measured after the possible time-zero intervention. -/
def IsPolicySubsolution (L : SpectrallyNegativeLevy P 𝓕) (q K : ℝ)
    (w h : ℝ → ℝ) : Prop :=
  IsStochasticSubsolution L q K w h ∧
  ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ,
    IsPolicy L q K x D ∧
    h x ≤ (∫ ω, controlledValueProcess L .through q K x w h D 0 ω ∂P) ∧
    Submartingale (controlledValueProcess L .through q K x w h D) 𝓕 P ∧
    UniformIntegrable (controlledValueProcess L .through q K x w h D) 1 P

end AvramDividend.Penalty2015


