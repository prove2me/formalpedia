-- Prove2me | Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
-- name    : RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:26:27.29029+00:00
-- url     : https://prove2.me/theorems/4e374d60-85ad-4456-a70b-0a4d819fa6c7
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13KInfRoot
-- statement:
--   The i-th K_infinity zero, indexed from one by the weak interval (13.6.1).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The i-th K_infinity zero, indexed from one by the weak interval (13.6.1). -/
def ch13KInfRoot (q : ℝ) (i : ℕ) : ℝ :=
  ch13RootIn (ch13KInf (q : ℂ))
    (-(q ^ (2 * i + 1))⁻¹) (-(q ^ (2 * i - 1))⁻¹)

end RamanujanLostNotebook.PartI

end


