-- Prove2me | Definitions.hex_60.hex_c8.Def_MarkovScattering_PositiveReturnCertificate
-- name    : MarkovScattering_PositiveReturnCertificate
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:02:19.050385+00:00
-- url     : https://prove2.me/theorems/60c80cff-ef3c-58c6-bcd3-d3e88354ff45
-- title:
--   Four-setting probe of a finite return spectrum
-- statement:
--   Defines a single-pole response, a finite weighted mixture of responses, and a linear combination of four readings that detects spread away from a candidate pole.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/PositiveReturnCertificate.lean#L16-L25

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four positive settings certify a single visible pole of a finite positive
return spectrum. The spectral representation of reversible returns is the input
to this algebraic theorem. -/

namespace MarkovScattering.PositiveReturnCertificate

open scoped BigOperators

noncomputable def mode (c s : ℝ) : ℝ := s / (1 - s * c)

noncomputable def readout {ι : Type*} [Fintype ι] (a : ℝ) (w c : ι → ℝ) (s : ℝ) : ℝ :=
  a + ∑ i, w i * mode (c i) s

/-- A linear combination of four readings which vanishes on a single pole at r. -/
noncomputable def probe (r : ℝ) (f : ℝ → ℝ) : ℝ :=
  8 * (2 - r)^2 * (f (1/2) - f (1/4))
    - 2 * (4 - 3*r)^2 * (f (3/4) - f (1/4))
    + (32/3) * (1 - r)^2 * (f 1 - f (1/4))



















end MarkovScattering.PositiveReturnCertificate


