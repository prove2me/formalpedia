-- Prove2me | Definitions.hex_46.hex_65.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaHalfQuotient
-- name    : RamanujanLostNotebook_PartI_ch17_ch17EtaHalfQuotient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:09:22.614974+00:00
-- url     : https://prove2.me/theorems/4665b87e-7740-4977-9037-a818dea3d2d4
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 17: ch17EtaHalfQuotient
-- statement:
--   Canonical analytic choice of u in (17.2.19), p.379, for q=exp(w).
--   Its square is f(-q^(1/5))/(q^(1/5)*f(-q^5)); the sign is positive when
--   w is negative real. At n the book's v is this function at n*w.
--   The factors are nonzero for Re(w)<0 and their fractional powers use w.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17.

import Mathlib
import Definitions.hex_1a.hex_a1.Def_RamanujanLostNotebook_PartI_ch17_ch17HalfEuler

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Canonical analytic choice of u in (17.2.19), p.379, for q=exp(w).
Its square is f(-q^(1/5))/(q^(1/5)*f(-q^5)); the sign is positive when
w is negative real. At n the book's v is this function at n*w.
The factors are nonzero for Re(w)<0 and their fractional powers use w. -/
noncomputable def ch17EtaHalfQuotient (w : ℂ) : ℂ :=
  Complex.exp (-w / 10) * ch17HalfEuler (w / 5) / ch17HalfEuler (5 * w)

end RamanujanLostNotebook.PartI

end


