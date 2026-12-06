-- Prove2me | Definitions.hex_7f.hex_28.Def_RamanujanLostNotebook_PartI_ch05_ch05EpsNumer
-- name    : RamanujanLostNotebook_PartI_ch05_ch05EpsNumer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:50:48.144987+00:00
-- url     : https://prove2.me/theorems/7f28f20d-8bd9-4079-bbd3-11f70c82d9e1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05EpsNumer
-- statement:
--   Periodic partial numerators of the unfolded self-referential fraction (5.3.1), p.133: 1,aq,…,aqⁿ,λ,aq,…,aqⁿ,λ,… . Indices start at 1; k=0 is unused. n is positive in statements.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Periodic partial numerators of the unfolded self-referential fraction (5.3.1), p.133: 1,aq,…,aqⁿ,λ,aq,…,aqⁿ,λ,… . Indices start at 1; k=0 is unused. n is positive in statements. -/
def ch05EpsNumer (n : ℕ) (a q lam : ℂ) (k : ℕ) : ℂ :=
  if k ≤ 1 then 1 else if (k - 1) % (n + 1) = 0 then lam
    else a * q ^ ((k - 1) % (n + 1))

end RamanujanLostNotebook.PartI

end


