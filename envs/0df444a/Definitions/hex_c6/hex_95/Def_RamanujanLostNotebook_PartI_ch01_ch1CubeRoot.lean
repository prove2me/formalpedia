-- Prove2me | Definitions.hex_c6.hex_95.Def_RamanujanLostNotebook_PartI_ch01_ch1CubeRoot
-- name    : RamanujanLostNotebook_PartI_ch01_ch1CubeRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:13:06.727356+00:00
-- url     : https://prove2.me/theorems/c695b6cb-907a-473e-9c89-0ba5c3a7ed95
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 1: ch1CubeRoot
-- statement:
--   Principal complex cube root for Section 1.10. The exponent is 1/3
--   as a complex number, using Mathlib's principal complex power. On a negative
--   real input it is not the real cube root; conjugation needs a branch guard.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Principal complex cube root for Section 1.10. The exponent is 1/3
as a complex number, using Mathlib's principal complex power. On a negative
real input it is not the real cube root; conjugation needs a branch guard. -/
noncomputable def ch1CubeRoot (z : ℂ) : ℂ :=
  z ^ (1 / 3 : ℂ)

end RamanujanLostNotebook.PartI

end


