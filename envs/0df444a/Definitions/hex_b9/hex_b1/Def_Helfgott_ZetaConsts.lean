-- Prove2me | Definitions.hex_b9.hex_b1.Def_Helfgott_ZetaConsts
-- name    : Helfgott_ZetaConsts
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T13:22:20.508019+00:00
-- url     : https://prove2.me/theorems/b9b132c4-ec86-5169-b369-a514db1ff660
-- title:
--   Helfgott ζ 误差项常数（自足副本）
-- statement:
--   q=1 支路误差常数的自足副本（平面名）：$B''_\zeta$、$J_l$、$Z_L$、$Z_3$、$c_3$、$E_1$、$E_2$、$V_\zeta$ 与 errZ，仅依赖 ZetaAPI 与 Mathlib。

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace Helfgott

/-- `B''_ζ(T) = 9200(|T|+22)(1.25(|T|+11))⁹ + 20(|T|+22)³(1.25(|T|+11))²`. -/
noncomputable def BPz2c (T : ℝ) : ℝ :=
  9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2

/-- `J_l(T₀) = ⌊T₀/3.48⌋₊ + 1`. -/
noncomputable def Jlc (T0 : ℝ) : ℕ := ⌊T0 / 3.48⌋₊ + 1

/-- Line windows (radius `2.3`) at `T₀`. -/
noncomputable def ZLc (B : ℝ → ℝ) (T0 : ℝ) : ℝ :=
  Real.log (B (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)

/-- Tail windows (radius `3`) at `T₀`. -/
noncomputable def Z3c (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B T0 / 0.355) / Real.log (10 / 3)

/-- Growth rate of the tail window count. -/
noncomputable def c3c (κ T0 : ℝ) : ℝ := κ * 4.4 / T0 / Real.log (10 / 3)

/-- `E₁` (Plancherel norms `Q₁`, `Q₂`). -/
noncomputable def E1c (B : ℝ → ℝ) (T0 Q1 Q2 : ℝ) : ℝ :=
  ZLc B T0 * ((1 / 3.48) * √(Q1 * (2 * (Jlc T0 * 3.48))) + √(Q2 * (2 * (Jlc T0 * 3.48))))

/-- `E₂` for a geometric tail `E_B ρ_B^k + E_A ρ_A^k`. -/
noncomputable def E2c (B : ℝ → ℝ) (κ T0 EB' EA' ρB ρA : ℝ) : ℝ :=
  EB' * (2 * Z3c B T0 / (1 - ρB) + 2 * c3c κ T0 / (1 - ρB) ^ 2) +
    EA' * (2 * Z3c B T0 / (1 - ρA) + 2 * c3c κ T0 / (1 - ρA) ^ 2)

/-- The vertical-line constant for `ζ`. -/
noncomputable def Vzc (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * (40 * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

/-- The error term of the explicit-formula bound for `ζ` (`q = 1`). -/
noncomputable def errZc (T0 δ x : ℝ) : ℝ :=
  E2c BPz2c 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) +
    E1c BPz2c T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    112 * Z3c BPz2c 0 / x + Vzc δ / (2 * π * (x * √x))

end Helfgott


