-- Prove2me | Definitions.hex_90.hex_8e.Def_RamanujanLostNotebook_PartI_ch08_ch08C1
-- name    : RamanujanLostNotebook_PartI_ch08_ch08C1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:57:41.421308+00:00
-- url     : https://prove2.me/theorems/908ef7f8-a1d0-4b83-933b-e0f0d69fe752
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 8: ch08C1
-- statement:
--   Linear coefficient of (8.5.3), p.214. The entire numerator
--   phi1+(lambda^2-1)*(...) is divided by (1-lambda*phi0)^2.
--   The constants are independent of lambda.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Linear coefficient of (8.5.3), p.214. The entire numerator
phi1+(lambda^2-1)*(...) is divided by (1-lambda*phi0)^2.
The constants are independent of lambda. -/
noncomputable def ch08C1 (lambda phi0 phi1 : ℝ) : ℝ :=
  (lambda + 1) / 2 +
    (phi1 + (lambda ^ 2 - 1) *
      (1 / 2 - 2 / 3 * lambda * phi0 + 1 / 4 * lambda ^ 2 * phi0 ^ 2)) /
      (1 - lambda * phi0) ^ 2

end RamanujanLostNotebook.PartI

end


