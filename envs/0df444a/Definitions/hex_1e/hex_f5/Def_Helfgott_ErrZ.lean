-- Prove2me | Definitions.hex_1e.hex_f5.Def_Helfgott_ErrZ
-- name    : Helfgott_ErrZ
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T13:12:47.757965+00:00
-- url     : https://prove2.me/theorems/1ef5235e-c28f-579e-a974-f487266acb0d
-- title:
--   Helfgott 误差项 errZ（q=1）
-- statement:
--   ζ 显式公式误差项：$E_2(T_0,\delta)+E_1(T_0)/\sqrt{x}+112Z_3(0)/x+V_\zeta(\delta)/(2\pi x\sqrt{x})$，取自 Helfgott 书的 q=1 情形。

import Mathlib
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError

open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace Helfgott

/-- The error term of the explicit-formula bound for `ζ` (`q = 1`):
`E₂(T₀,δ) + E₁(T₀)/√x + 112 Z₃(0)/x + V_ζ δ/(2π x √x)`. -/
noncomputable def errZ (T0 δ x : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) +
    E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    112 * Z3g BPz2 0 / x + Vz δ / (2 * π * (x * √x))

end Helfgott


