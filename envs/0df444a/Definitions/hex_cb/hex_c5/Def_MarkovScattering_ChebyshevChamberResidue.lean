-- Prove2me | Definitions.hex_cb.hex_c5.Def_MarkovScattering_ChebyshevChamberResidue
-- name    : MarkovScattering_ChebyshevChamberResidue
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:36:31.948144+00:00
-- url     : https://prove2.me/theorems/cbc54fac-9631-57ba-be00-7ebbe27b19cb
-- title:
--   Chebyshev angular normalization density
-- statement:
--   Defines the right-residue density of a numerator in the angular normalization of the consecutive Chebyshev curve.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0a613ca9ffe9ac5353c9338115bc09c7c380f6f1/MarkovScattering/ChebyshevChamberResidue.lean#L22-L26

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

namespace MarkovScattering.ChebyshevChamber

open Filter Topology Polynomial Polynomial.Chebyshev Real

noncomputable section

/-- The right-residue density in angular normalization coordinates. -/
def normalizedAngleDensity (d : ℤ) (P : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  P (cos (((d - 1 : ℤ) : ℝ) * θ)) (cos ((d : ℝ) * θ)) *
    ((-((d - 1 : ℤ) : ℝ) * sin (((d - 1 : ℤ) : ℝ) * θ)) /
      (-((T ℝ (d - 1)).derivative).eval (cos ((d : ℝ) * θ))))

end
end MarkovScattering.ChebyshevChamber


