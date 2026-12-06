-- Prove2me | Definitions.hex_d7.hex_15.Def_RamanujanLostNotebook_PartI_ch08_ch08C2
-- name    : RamanujanLostNotebook_PartI_ch08_ch08C2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:57:39.517982+00:00
-- url     : https://prove2.me/theorems/d715154f-7129-4a25-87cc-fad4866d833e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 8: ch08C2
-- statement:
--   Quadratic coefficient of (8.5.3), p.214. The first fraction has
--   both phi2 and the degree-five factor in its numerator, preceded by a minus
--   sign. The final squared expression is divided by the cube of the regular
--   linear factor. This is a coefficient, not an asserted continued-fraction value.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Quadratic coefficient of (8.5.3), p.214. The first fraction has
both phi2 and the degree-five factor in its numerator, preceded by a minus
sign. The final squared expression is divided by the cube of the regular
linear factor. This is a coefficient, not an asserted continued-fraction value. -/
noncomputable def ch08C2 (lambda phi0 phi1 phi2 : ℝ) : ℝ :=
  lambda * (lambda + 1) * (lambda + 2) / 12 -
    (phi2 + lambda * (lambda ^ 2 - 1) * (lambda ^ 2 - 4) *
      (1 / 45 - 1 / 36 * lambda * phi0 +
        1 / 112 * (lambda ^ 2 + 1 / 3) * phi0 ^ 2)) /
      (1 - lambda * phi0) ^ 2 -
    lambda / (1 - lambda * phi0) ^ 3 *
      (phi1 + (lambda ^ 2 - 1) / 6 * (1 - 1 / 2 * lambda * phi0)) ^ 2

end RamanujanLostNotebook.PartI

end


