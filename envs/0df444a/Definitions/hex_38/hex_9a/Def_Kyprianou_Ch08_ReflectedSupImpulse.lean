-- Prove2me | Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
-- name    : Kyprianou_Ch08_ReflectedSupImpulse
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T12:41:55.280894+00:00
-- url     : https://prove2.me/theorems/389ae50d-3551-562a-988c-fcdeefd6fb66
-- title:
--   Dyadic impulse dividend approximation to strict drawdown
-- statement:
--   Pay a fixed increment whenever the original process passes a new upper record grid level. Subtract these payments from the source surplus and take strict ruin of the resulting surplus. The analytic and stochastic obligations give its geometric renewal formula and convergence to the actual reflected transform.
-- source:
--   Kyprianou (2006), Theorem 8.10(i), supporting impulse approximation.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch08.StageB

/-- Coarse-to-fine impulse spacing in the barrier approximation. -/
noncomputable def supImpulseSpacing (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- Pay one impulse at each successive strict crossing of an upper record
grid level. A level is treated as paid at the crossing's infimum clock,
also when upward passage creeps at the boundary itself. -/
noncomputable def supImpulsePayments {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (x ε : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup {v : ℝ | ∃ n : ℕ, v = (n : ℝ) * ε ∧
    (n = 0 ∨ tauPlus X (x + v) ω ≤ (t : WithTop ℝ≥0))}

/-- Under a fixed impulse step, reserve starts at a-x; at level a+ε
the policy pays ε and returns to a. -/
noncomputable def supImpulseReserve {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (x a ε : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  a - x + X t ω - supImpulsePayments X x ε t ω

noncomputable def supImpulseRuin {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (x a ε : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  tauMinus (supImpulseReserve X x a ε) 0 ω

/-- Discounted joint strict ruin payoff for the impulse reserves. -/
noncomputable def supImpulsePayoff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (q θ x a ε : ℝ) (ω : Ω) : ℝ :=
  match supImpulseRuin X x a ε ω with
  | ⊤ => 0
  | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) - θ * (a - supImpulseReserve X x a ε t ω))

noncomputable def generalisedZ (p θ : ℝ) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.exp (θ * z) * Zscale p (tiltedScale θ W) z

/-- Geometric renewal over successive dividend impulses. The formula asks
for a nonzero denominator only for evaluating the secant, not for payoff
integrability. -/
def SupImpulseRenewalObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ (q θ x a ε : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x ≤ a → 0 < ε →
      Integrable (fun ω => Real.exp (θ * D.X 1 ω)) P →
      let G := generalisedZ (q - ψ θ) θ (W q)
      Integrable (supImpulsePayoff D.X q θ x a ε) P ∧
      (W q (a + ε) - W q a ≠ 0 →
        (∫ ω, supImpulsePayoff D.X q θ x a ε ω ∂P) =
          Real.exp (-θ * a) * (G (a - x) -
            W q (a - x) * ((G (a + ε) - G a) / (W q (a + ε) - W q a))))

/-- Source-faithful convergence of the dyadic impulse approximation to the
strict drawdown transform. An integrable coarse approximation at discount
zero is sufficient for dominance of negative-tilt payoffs. -/
def SupImpulseConvergenceObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q θ x a : ℝ),
    0 ≤ q → 0 < a → 0 ≤ x → x ≤ a →
    Integrable (supImpulsePayoff D.X 0 θ x a 1) P →
    Tendsto (fun n => ∫ ω, supImpulsePayoff D.X q θ x a (supImpulseSpacing n) ω ∂P)
      atTop (𝓝 (∫ ω, reflectedSupJointPayoff D.X q θ x a ω ∂P))

end Kyprianou.Ch08.StageB


