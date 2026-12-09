-- Prove2me | Definitions.hex_6d.hex_56.Def_RamanujanLostNotebook_PartI_ch10_ch10Nu
-- name    : RamanujanLostNotebook_PartI_ch10_ch10Nu
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:37:52.589326+00:00
-- url     : https://prove2.me/theorems/6d56dd08-5417-4b53-ad4c-766902fb73a2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 10: ch10Nu
-- statement:
--   The regular-point quotient representation of nu(N) in (10.2.1), p.242.
--   This finite partial sum times (q;q)_N agrees with the polynomial numerator when
--   q^k≠1 for 1≤k≤N. It is used only in the disk limit and the regular-point finite
--   expansion; ch10NuPoly supplies the all-complex polynomial recurrence (10.2.2).
--   At roots of unity this totalized quotient is not the source's polynomial value.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10.

import Mathlib
import Definitions.hex_3c.hex_3a.Def_RamanujanLostNotebook_PartI_ch10_ch10NuPoly
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The regular-point quotient representation of nu(N) in (10.2.1), p.242.
This finite partial sum times (q;q)_N agrees with the polynomial numerator when
q^k≠1 for 1≤k≤N. It is used only in the disk limit and the regular-point finite
expansion; ch10NuPoly supplies the all-complex polynomial recurrence (10.2.2).
At roots of unity this totalized quotient is not the source's polynomial value. -/
noncomputable def ch10Nu (q : ℂ) (N : ℕ) : ℂ :=
  qPoch q q N * ∑ j ∈ Finset.range (N + 1), q ^ (j ^ 2) / qPoch q q j

end RamanujanLostNotebook.PartI

end


