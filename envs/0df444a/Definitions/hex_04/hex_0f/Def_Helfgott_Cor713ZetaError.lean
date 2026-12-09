-- Prove2me | Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
-- name    : Helfgott_Cor713ZetaError
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T07:39:42.349139+00:00
-- url     : https://prove2.me/theorems/040fee70-6ee4-5735-ae63-eed365d0b232
-- title:
--   The `q = 1` (`ζ`) error term of [H, Cor 9.3.3] and its numerical auxiliaries
-- statement:
--   Defines the ζ-side constants used in [H, Cor 9.3.3] and [H, Cor 7.1.3] for modulus 1: the Jensen bound BPz2 for |ζ| on the disc of radius 10, the zero-count windows ZLg (radius 2.3) and Z3g (radius 3), the tail growth rate c3g, the Plancherel constants E1g and E2g, the vertical-line constant Vz, and the error term err933Z = E2g + 1.37259 E1g/√x + 1.92182(112 Z3g)/x + 2.74517 Vz/(2π x √x).
-- source:
--   Helfgott, *The ternary Goldbach conjecture* (book draft), §7.1, Cor 7.1.3 and Cor 9.3.3 (ζ case)

import Mathlib
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError

open Real

namespace Helfgott

/-- `B''_ζ(T) = 9200 (|T|+22)(1.25(|T|+11))⁹ + 20 (|T|+22)³(1.25(|T|+11))²`, the Jensen bound for
`|ζ|` on the disc `|z − (2+iT)| ≤ 10`. -/
noncomputable def BPz2 (T : ℝ) : ℝ :=
  9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2

/-- Line windows (radius `2.3`), at `T₀`. -/
noncomputable def ZLg (B : ℝ → ℝ) (T0 : ℝ) : ℝ :=
  Real.log (B (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)

/-- Tail windows (radius `3`). -/
noncomputable def Z3g (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B T0 / 0.355) / Real.log (10 / 3)

/-- The growth rate of the tail window count, for a datum with `κ` zeros per `4.4` of height. -/
noncomputable def c3g (κ T0 : ℝ) : ℝ := κ * 4.4 / T0 / Real.log (10 / 3)

/-- `E₁` for Plancherel bounds `Q₁ ≥ ∫|F|²`, `Q₂ ≥ ∫|F'|²`. -/
noncomputable def E1g (B : ℝ → ℝ) (T0 Q1 Q2 : ℝ) : ℝ :=
  ZLg B T0 * ((1 / 3.48) * √(Q1 * (2 * (Jl T0 * 3.48))) + √(Q2 * (2 * (Jl T0 * 3.48))))

/-- `E₂` for a geometric tail `E_B ρ_B^k + E_A ρ_A^k`. -/
noncomputable def E2g (B : ℝ → ℝ) (κ T0 EB' EA' ρB ρA : ℝ) : ℝ :=
  EB' * (2 * Z3g B T0 / (1 - ρB) + 2 * c3g κ T0 / (1 - ρB) ^ 2) +
    EA' * (2 * Z3g B T0 / (1 - ρA) + 2 * c3g κ T0 / (1 - ρA) ^ 2)

/-- The vertical-line constant for `ζ`. -/
noncomputable def Vz (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * (40 * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

/-- The error term of [H, Cor 9.3.3] for `ζ` (`q = 1`) at `T₀`. -/
noncomputable def err933Z (T0 δ x : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) +
    1.37259 * E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    1.92182 * (112 * Z3g BPz2 0) / x + 2.74517 * Vz δ / (2 * π * (x * √x))

end Helfgott


