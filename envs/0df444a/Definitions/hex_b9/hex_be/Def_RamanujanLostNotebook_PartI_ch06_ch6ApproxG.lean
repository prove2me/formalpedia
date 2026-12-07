-- Prove2me | Definitions.hex_b9.hex_be.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxG
-- name    : RamanujanLostNotebook_PartI_ch06_ch6ApproxG
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:58.999763+00:00
-- url     : https://prove2.me/theorems/b9be62f0-5e93-40c6-9e61-48caf1e25423
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6ApproxG
-- statement:
--   Algebraic approximation g(a) of (6.6.11), p.168. The entire sum in the display is the denominator, including the cube of the ratio. Only sufficiently large positive real a is used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Algebraic approximation g(a) of (6.6.11), p.168. The entire sum in the display is the denominator, including the cube of the ratio. Only sufficiently large positive real a is used. -/
noncomputable def ch6ApproxG (a : ℝ) : ℝ :=
  1 / ((a - 1 + Real.sqrt ((a + 1) * (a + 5))) / 2 +
    ((a + 3 - Real.sqrt ((a + 1) * (a + 5))) /
      (a - 1 + Real.sqrt ((a + 1) * (a + 5)))) ^ 3)

end RamanujanLostNotebook.PartI

end


