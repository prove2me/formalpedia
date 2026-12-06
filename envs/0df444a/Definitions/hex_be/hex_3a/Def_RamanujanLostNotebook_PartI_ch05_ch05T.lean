-- Prove2me | Definitions.hex_be.hex_3a.Def_RamanujanLostNotebook_PartI_ch05_ch05T
-- name    : RamanujanLostNotebook_PartI_ch05_ch05T
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:03.824256+00:00
-- url     : https://prove2.me/theorems/be3affe1-a696-40de-96ec-588f2102d227
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05T
-- statement:
--   The positive real root t=2^(1/3)(k k′)^(1/12), k′=sqrt(1−k²), in Entries 5.4.1, 5.4.3 and 5.4.4. Only 0<k<1 is used, so the base of every real power is positive.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The positive real root t=2^(1/3)(k k′)^(1/12), k′=sqrt(1−k²), in Entries 5.4.1, 5.4.3 and 5.4.4. Only 0<k<1 is used, so the base of every real power is positive. -/
noncomputable def ch05T (k : ℝ) : ℝ :=
  Real.rpow 2 (1 / 3 : ℝ) * Real.rpow (k * Real.sqrt (1 - k ^ 2)) (1 / 12 : ℝ)

end RamanujanLostNotebook.PartI

end


