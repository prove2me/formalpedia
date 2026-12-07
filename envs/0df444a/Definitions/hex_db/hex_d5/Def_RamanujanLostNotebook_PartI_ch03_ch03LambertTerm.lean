-- Prove2me | Definitions.hex_db.hex_d5.Def_RamanujanLostNotebook_PartI_ch03_ch03LambertTerm
-- name    : RamanujanLostNotebook_PartI_ch03_ch03LambertTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:05:59.39398+00:00
-- url     : https://prove2.me/theorems/dbd57978-e279-418d-b70a-664e82f8cece
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03LambertTerm
-- statement:
--   The (n+1)-indexed Lambert summand n q^n/(1-q^n) minus
--   k n q^{kn}/(1-q^{kn}), used for k=5,25 on pp. 87–89. Starting at
--   n+1 avoids an artificial 0/0 summand. Denominators are nonzero for |q|<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The (n+1)-indexed Lambert summand n q^n/(1-q^n) minus
k n q^{kn}/(1-q^{kn}), used for k=5,25 on pp. 87–89. Starting at
n+1 avoids an artificial 0/0 summand. Denominators are nonzero for |q|<1. -/
def ch03LambertTerm (q : ℂ) (k n : ℕ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) -
    (k : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (k * (n + 1)) / (1 - q ^ (k * (n + 1)))

end RamanujanLostNotebook.PartI

end


