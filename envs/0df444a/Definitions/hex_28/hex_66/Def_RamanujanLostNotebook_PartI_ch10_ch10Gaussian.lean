-- Prove2me | Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
-- name    : RamanujanLostNotebook_PartI_ch10_ch10Gaussian
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:35:07.910273+00:00
-- url     : https://prove2.me/theorems/2866b4e4-51d1-48a5-a98b-3f8353bd6dc2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 10: ch10Gaussian
-- statement:
--   The Gaussian coefficient of printed p.243. A signed lower index is essential:
--   when j=M the second coefficient in (10.2.10) has lower index -1 and must be zero.
--   For 0≤m≤n this is (q;q)_n/((q;q)_m (q;q)_(n-m)); otherwise it is zero.
--   Statements exclude zeros of the finite denominators rather than use division by zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The Gaussian coefficient of printed p.243. A signed lower index is essential:
when j=M the second coefficient in (10.2.10) has lower index -1 and must be zero.
For 0≤m≤n this is (q;q)_n/((q;q)_m (q;q)_(n-m)); otherwise it is zero.
Statements exclude zeros of the finite denominators rather than use division by zero. -/
noncomputable def ch10Gaussian (q : ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  if 0 ≤ m ∧ m ≤ (n : ℤ) then
    qPoch q q n / (qPoch q q m.toNat * qPoch q q ((n : ℤ) - m).toNat)
  else 0

end RamanujanLostNotebook.PartI

end


