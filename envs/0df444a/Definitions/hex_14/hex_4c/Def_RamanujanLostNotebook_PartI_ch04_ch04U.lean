-- Prove2me | Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
-- name    : RamanujanLostNotebook_PartI_ch04_ch04U
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:00:07.03099+00:00
-- url     : https://prove2.me/theorems/144c034c-b4a6-4418-a9e9-0e0839ea36ce
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04U
-- statement:
--   The integer coefficient u_n of 1/C(q), (4.1.7), printed p.108.
--   The polynomial with cutoff n is exact in degree n. Initial values: 1,-1,1,0,-1,1,-1,1,0,-1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The integer coefficient u_n of 1/C(q), (4.1.7), printed p.108.
The polynomial with cutoff n is exact in degree n. Initial values: 1,-1,1,0,-1,1,-1,1,0,-1. -/
def ch04U (n : ℕ) : ℤ := (ch04ProductTrunc true n).coeff n

end RamanujanLostNotebook.PartI

end


