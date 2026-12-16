-- Prove2me | Definitions.hex_4e.hex_6a.Def_RamanujanLostNotebook_PartII_ch06_ch06PartialTheta
-- name    : RamanujanLostNotebook_PartII_ch06_ch06PartialTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:24:00.777608+00:00
-- url     : https://prove2.me/theorems/4e6a0312-a923-44d4-be39-768dc67f2319
-- title:
--   Ramanujan's Lost Notebook Part II, Ch. 6: ch06PartialTheta
-- statement:
--   The two-variable partial theta ψ(a,q) of Section 6.4, printed p.129.
--   The coefficient of q^(n(n+1)/2) is a^n. At a=1 this is thetaPsi q;
--   for every complex a it converges absolutely on |q|<1, including q=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartII

/-- The two-variable partial theta ψ(a,q) of Section 6.4, printed p.129.
The coefficient of q^(n(n+1)/2) is a^n. At a=1 this is thetaPsi q;
for every complex a it converges absolutely on |q|<1, including q=0. -/
def ch06PartialTheta (a q : ℂ) : ℂ :=
  ∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2)

end RamanujanLostNotebook.PartII

end


