-- Prove2me | Definitions.hex_db.hex_1b.Def_MarkovScattering_MomentumSubtractedBubble
-- name    : MarkovScattering_MomentumSubtractedBubble
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:24:54.446815+00:00
-- url     : https://prove2.me/theorems/db1b289f-61c7-5cd8-9ae0-1e0da7df82ca
-- title:
--   Four-dimensional Euclidean bubble with zero-momentum subtraction
-- statement:
--   Defines the ordinary massive scalar propagator, the difference between the bubble integrands at external momentum p and at zero, and the quadratic shift numerator.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphMomentumBubbleMomentumSubtraction.lean#L11-L20

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open scoped BigOperators

def ordinaryBubblePropagator (m : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  (m^2 + ∑ j, (k j)^2)⁻¹

def bubbleMomentumDifference (a b : ℝ) (p k : Fin 4 → ℝ) : ℝ :=
  ordinaryBubblePropagator a k * (ordinaryBubblePropagator b (k+p) - ordinaryBubblePropagator b k)

def bubbleShiftNumerator (p k : Fin 4 → ℝ) : ℝ :=
  ∑ j, (2 * k j * p j + (p j)^2)

end
end MarkovScattering.GraphMomentum.Polygon


