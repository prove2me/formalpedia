-- Prove2me | Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
-- name    : MarkovScattering_BeamNormal
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:19:06.161072+00:00
-- url     : https://prove2.me/theorems/b11d33cb-04f1-5524-8fb3-43a000203437
-- title:
--   Leading beam-normal Møller response at finite mass
-- statement:
--   Defines the analytic leading response, its numerator and angular normalization, and its high-energy expression in terms of the mass-to-momentum parameter and scattering angle.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/BeamNormalAsymmetry.lean#L23-L61

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace MarkovScattering.BeamNormalAsymmetry

open Real Filter Topology

/-- `a = (1 - cos θ)/2 = sin²(θ/2)`. -/
noncomputable def aa (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2

/-- `d = (1 + cos θ)/2 = cos²(θ/2)`. -/
noncomputable def dd (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

/-- The return odds `R = 4 / sin² θ` of the chain at rates `-t`, `-u`. -/
noncomputable def retOdds (θ : ℝ) : ℝ := 4 / Real.sin θ ^ 2

/-- The denominator `W = [(2+κ)² R (R-3) + 4 (1+R)] / 4` (quoted from the note, equation (6)). -/
noncomputable def W (κ θ : ℝ) : ℝ :=
  ((2 + κ) ^ 2 * retOdds θ * (retOdds θ - 3) + 4 * (1 + retOdds θ)) / 4

/-- The numerator `3a(2+2d+κ) ln a - 3d(2+2a+κ) ln d - c sn²` of equation (6). -/
noncomputable def numer (κ θ : ℝ) : ℝ :=
  3 * aa θ * (2 + 2 * dd θ + κ) * Real.log (aa θ)
    - 3 * dd θ * (2 + 2 * aa θ + κ) * Real.log (dd θ) - Real.cos θ * Real.sin θ ^ 2

/-- The closed form of equation (6) with its prefactor `m/p = √κ` removed. -/
noncomputable def G (κ θ : ℝ) : ℝ := numer κ θ / (Real.sin θ ^ 3 * W κ θ)

/-- The beam-normal asymmetry in units of alpha at any mass, equation (6):
`A_n/α = √κ · G`. -/
noncomputable def asym (κ θ : ℝ) : ℝ := Real.sqrt κ * G κ θ

/-- The high-energy function `h(θ)`: the massless numerator written as
`3(3-c²) ln tan²(θ/2) - 6c ln(sn²/4) - 2c sn²`, times `sn/(3+c²)²`. -/
noncomputable def h (θ : ℝ) : ℝ :=
  (3 * (3 - Real.cos θ ^ 2) * Real.log (Real.tan (θ / 2) ^ 2)
      - 6 * Real.cos θ * Real.log (Real.sin θ ^ 2 / 4) - 2 * Real.cos θ * Real.sin θ ^ 2)
    * Real.sin θ / (3 + Real.cos θ ^ 2) ^ 2

/-- The high-energy form `(m/√s) h(θ)` of the asymmetry in units of alpha, in terms of `κ`:
`m/√s = √κ / (2 √(1+κ))`. -/
noncomputable def highEnergy (κ θ : ℝ) : ℝ := Real.sqrt κ / (2 * Real.sqrt (1 + κ)) * h θ
end MarkovScattering.BeamNormalAsymmetry


