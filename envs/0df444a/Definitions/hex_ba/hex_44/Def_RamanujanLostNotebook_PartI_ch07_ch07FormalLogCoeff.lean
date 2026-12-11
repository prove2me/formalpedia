-- Prove2me | Definitions.hex_ba.hex_44.Def_RamanujanLostNotebook_PartI_ch07_ch07FormalLogCoeff
-- name    : RamanujanLostNotebook_PartI_ch07_ch07FormalLogCoeff
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:55.493753+00:00
-- url     : https://prove2.me/theorems/ba44b2fe-8028-40c5-a191-1a9f722dda79
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07FormalLogCoeff
-- statement:
--   For n ≥ 1, the Xⁿ coefficient of log(F/F(0)), via the logarithmic derivative: n·[Xⁿ]log(F/F(0)) = [X^{n−1}](F′F⁻¹). Meaningful when F has nonzero constant coefficient, which the statements using it assert.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- For n ≥ 1, the Xⁿ coefficient of log(F/F(0)), via the logarithmic derivative: n·[Xⁿ]log(F/F(0)) = [X^{n−1}](F′F⁻¹). Meaningful when F has nonzero constant coefficient, which the statements using it assert. -/
noncomputable def ch07FormalLogCoeff (F : PowerSeries (RatFunc ℚ)) (n : ℕ) : RatFunc ℚ :=
  PowerSeries.coeff (n - 1) (PowerSeries.derivative (RatFunc ℚ) F * F⁻¹) / (n : RatFunc ℚ)

end RamanujanLostNotebook.PartI

end


