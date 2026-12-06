-- Prove2me | Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
-- name    : RamanujanLostNotebook_PartI_ch05_ch05AInt
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:59:09.244872+00:00
-- url     : https://prove2.me/theorems/dc543b4c-cd06-430d-b70d-84ddf0850b3f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05AInt
-- statement:
--   Integer-index version of Aₙ with the source conventions A₋₁=1 and A₋₂=0 (p.134). More negative indices are assigned 0 but never used by these statements.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Integer-index version of Aₙ with the source conventions A₋₁=1 and A₋₂=0 (p.134). More negative indices are assigned 0 but never used by these statements. -/
def ch05AInt (a q : ℂ) (n : ℤ) : ℂ :=
  if n = -1 then 1 else if n < 0 then 0 else ch05A a q n.toNat

end RamanujanLostNotebook.PartI

end


