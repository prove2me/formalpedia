-- Prove2me | Definitions.hex_0a.hex_42.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi4
-- name    : RamanujanLostNotebook_PartI_ch07_ch07Chi4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:32.073009+00:00
-- url     : https://prove2.me/theorems/0a42ff27-24da-45d2-b560-f56ac7fafa37
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07Chi4
-- statement:
--   The primitive odd character modulo 4: residues 0,1,2,3 have values 0,1,0,-1. Used in Entry 7.3.2.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The primitive odd character modulo 4: residues 0,1,2,3 have values 0,1,0,-1. Used in Entry 7.3.2. -/
def ch07Chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

end RamanujanLostNotebook.PartI

end


