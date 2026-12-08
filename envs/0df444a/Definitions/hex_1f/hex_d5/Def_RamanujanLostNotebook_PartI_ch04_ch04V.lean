-- Prove2me | Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
-- name    : RamanujanLostNotebook_PartI_ch04_ch04V
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:59:07.49799+00:00
-- url     : https://prove2.me/theorems/1fd55a27-84dd-448a-8da7-26e95a14a192
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04V
-- statement:
--   The integer coefficient v_n of C(q), (4.1.4), printed p.107.
--   The polynomial with cutoff n is exact in degree n. Initial values: 1,1,0,-1,0,1,1,-1,-2,0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The integer coefficient v_n of C(q), (4.1.4), printed p.107.
The polynomial with cutoff n is exact in degree n. Initial values: 1,1,0,-1,0,1,1,-1,-2,0. -/
def ch04V (n : ℕ) : ℤ := (ch04ProductTrunc false n).coeff n

end RamanujanLostNotebook.PartI

end


