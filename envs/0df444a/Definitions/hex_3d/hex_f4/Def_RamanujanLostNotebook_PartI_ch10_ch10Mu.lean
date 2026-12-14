-- Prove2me | Definitions.hex_3d.hex_f4.Def_RamanujanLostNotebook_PartI_ch10_ch10Mu
-- name    : RamanujanLostNotebook_PartI_ch10_ch10Mu
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:32:32.138818+00:00
-- url     : https://prove2.me/theorems/3df40b9e-ceee-4de5-b129-ccf3e4cb081b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 10: ch10Mu
-- statement:
--   The numerator mu(N) of (10.2.23), p.247, using the second Rogers–Ramanujan
--   series. The extra exponent j distinguishes it from nu(N); the common denominator
--   is again (q;q)_N, including the N=0 value 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The numerator mu(N) of (10.2.23), p.247, using the second Rogers–Ramanujan
series. The extra exponent j distinguishes it from nu(N); the common denominator
is again (q;q)_N, including the N=0 value 1. -/
noncomputable def ch10Mu (q : ℂ) (N : ℕ) : ℂ :=
  qPoch q q N * ∑ j ∈ Finset.range (N + 1), q ^ (j ^ 2 + j) / qPoch q q j

end RamanujanLostNotebook.PartI

end


