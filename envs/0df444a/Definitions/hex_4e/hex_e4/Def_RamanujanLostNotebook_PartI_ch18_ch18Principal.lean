-- Prove2me | Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal
-- name    : RamanujanLostNotebook_PartI_ch18_ch18Principal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:33:16.052999+00:00
-- url     : https://prove2.me/theorems/4ee4fb9f-8f3c-45c4-b79b-4ad405f99633
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18Principal
-- statement:
--   The principal character for the prime moduli 3 and 7 in pp.402,405,407:
--   zero at multiples of the modulus, one otherwise.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The principal character for the prime moduli 3 and 7 in pp.402,405,407:
zero at multiples of the modulus, one otherwise. -/
def ch18Principal (p n : ℕ) : ℤ :=
  if p ∣ n then 0 else 1

end RamanujanLostNotebook.PartI

end


