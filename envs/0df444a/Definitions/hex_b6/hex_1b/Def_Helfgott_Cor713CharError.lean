-- Prove2me | Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
-- name    : Helfgott_Cor713CharError
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T07:06:47.425399+00:00
-- url     : https://prove2.me/theorems/b61b84b9-1bf4-566d-a34f-6f4a6bc9975b
-- title:
--   The `q ≥ 2` error term of [H, Cor 9.3.3] and its numerical auxiliaries
-- statement:
--   The error term of [H, Cor 9.3.3] in its `q ≥ 2` (primitive character) form, together with the numerical
--   auxiliaries it is built from. `B'_T = 1400 q⁹(q+1)(|T|+22)(1.25(|T|+11))^{10}` is Jensen's bound for
--   `|L(s,χ)|` on the disc `|z-(2+iT)| ≤ 10`; `Z_L`, `Z_3` are the zero counts per line / tail window
--   (radii `2.3`, `3`) with growth rate `c₃`; `E_{0,b}`, `E_{1,b}`, `E_{2,b}`, `V_b` are the four pieces of
--   the explicit-formula error (the `1/y`, `1/√y`, zero-decay and vertical-line contributions);
--   `err933New q T₀ δ x` is their combination
--   `E_{2,b} + 1.37259 E_{1,b}/√x + 1.92182 E_{0,b}/x + 2.74517 V_b/(2π x√x)`.
-- source:
--   Helfgott, The Ternary Goldbach Conjecture, MajorArcs/Cor933.lean (err933New) and Explicit/ZeroSumBound.lean, Explicit/ExplicitBound.lean (BP, DN, thetaD, E1b, E0b, Vb)

import Mathlib

open Real

namespace Helfgott

/-- `B'_T = 1400 q⁹ (q+1)(|T|+22)(1.25(|T|+11))^{10}` bounds `|L|` on `|z − (2 + iT)| ≤ 10`. -/
noncomputable def BP (N : ℕ) (T : ℝ) : ℝ :=
  1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ (10 : ℝ)

/-- Number of `3.48`-windows above `T₀`. -/
noncomputable def Jl (T0 : ℝ) : ℕ := ⌊T0 / 3.48⌋₊ + 1

/-- `D_N = log(512 N⁹ (N+1) / 0.355)`. -/
noncomputable def DN (N : ℕ) : ℝ := Real.log (512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) / 0.355)

/-- `θ_δ = 0.28/(1 + |δ|)`. -/
noncomputable def thetaD (δ : ℝ) : ℝ := 0.28 / (1 + |δ|)

/-- Zeros per line window (radius `2.3`). -/
noncomputable def ZL (N : ℕ) (T0 : ℝ) : ℝ :=
  Real.log (BP N (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)

/-- Zeros per tail window (radius `3`) at `T₀`. -/
noncomputable def Z3 (N : ℕ) (T0 : ℝ) : ℝ := Real.log (BP N T0 / 0.355) / Real.log (10 / 3)

/-- The growth rate `c₃` of the tail window count. -/
noncomputable def c3 (T0 : ℝ) : ℝ := 11 * 4.4 / T0 / Real.log (10 / 3)

/-- `E_{0,b}`: the `1/y` term of the `q ≥ 2` error. -/
noncomputable def E0b (N : ℕ) : ℝ := 112 * (Real.log (BP N 0 / 0.355) / Real.log (10 / 3))

/-- `E_{1,b}`: the `1/√x` term of the `q ≥ 2` error. -/
noncomputable def E1b (N : ℕ) (T0 : ℝ) : ℝ :=
  ZL N T0 * ((1 / 3.48) * √(2 * π * 0.6647 * (2 * (Jl T0 * 3.48))) +
    √(2 * π * 0.1707 * (2 * (Jl T0 * 3.48))))

/-- `ρ_B = e^{-0.1398·4.4}`. -/
noncomputable def rhoB : ℝ := Real.exp (-(0.1398 * 4.4))

/-- `ρ_A(δ) = e^{-1.93·4.4/(π(|δ|+1))}`. -/
noncomputable def rhoA (δ : ℝ) : ℝ := Real.exp (-(1.93 * 4.4 / (π * (|δ| + 1))))

/-- `0.892 T₀ e^{−0.1598 T₀}` (regime B at `T₀`). -/
noncomputable def EB (T0 : ℝ) : ℝ := 0.892 * T0 * Real.exp (-0.1598 * T0)

/-- `0.588 u₀² e^{−0.1065 u₀²}`, `u₀ = T₀/(π|δ|)` (regime A at `T₀`), `0` at `δ = 0`. -/
noncomputable def EA (T0 δ : ℝ) : ℝ :=
  if δ = 0 then 0 else 0.588 * (T0 / (π * |δ|)) ^ 2 * Real.exp (-0.1065 * (T0 / (π * |δ|)) ^ 2)

/-- `E_{2,b}`: the zero-decay part of the `q ≥ 2` error. -/
noncomputable def E2b (N : ℕ) (T0 δ : ℝ) : ℝ :=
  EB T0 * (2 * Z3 N T0 / (1 - rhoB) + 2 * c3 T0 / (1 - rhoB) ^ 2) +
    EA T0 δ * (2 * Z3 N T0 / (1 - rhoA δ) + 2 * c3 T0 / (1 - rhoA δ) ^ 2)

/-- The vertical-line constant `V = 112 (2/log 2 + 4.8)((D_N + 37)(2/θ_δ) + 2.6 (2/θ_δ²))`. -/
noncomputable def Vb (N : ℕ) (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * ((DN N + 37) * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

/-- The error term of [H, Cor 9.3.3] for `q ≥ 2` (primitive `χ`) at `T₀`. -/
noncomputable def err933New (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  E2b q T0 δ + 1.37259 * E1b q T0 / √x + 1.92182 * E0b q / x +
    2.74517 * Vb q δ / (2 * π * (x * √x))

end Helfgott


