-- Prove2me | Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
-- name    : RamanujanLostNotebook_PartI_shared_thetaChi
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:16:13.516291+00:00
-- url     : https://prove2.me/theorems/193ad1fd-0207-43ec-a0e5-cc358634c4e3
-- title:
--   Ramanujan's Lost Notebook Part I, shared: thetaChi
-- statement:
--   Ramanujan's `χ(q) = (-q; q^2)_∞` ((5.4.1), p. 137).  Part I first introduces it through
--   `χ(-q) := (q; q^2)_∞` ((1.1.9), p. 11); that is `thetaChi (-q)`, because `(-q)^2 = q^2`.
--
--   Domain: `‖q‖ < 1`.  Classical relations in Ramanujan's notation, such as
--   `χ(q) = f(q) / f(-q^2) = φ(q) / f(q)`, i.e. `thetaChi q = eulerF (-q) / eulerF (q ^ 2)`,
--   are theorems about these definitions.
--   Totalization: that of `qPochInf`; `thetaChi 0 = 1`.
--   Reference: Taylor expansion `1 + q + q^3 + q^4 + q^5 + q^6 + q^7 + 2q^8 + 2q^9 + …`;
--   `thetaChi (1/5) = 1.2100032051692334160…`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005.

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Ramanujan's `χ(q) = (-q; q^2)_∞` ((5.4.1), p. 137).  Part I first introduces it through
`χ(-q) := (q; q^2)_∞` ((1.1.9), p. 11); that is `thetaChi (-q)`, because `(-q)^2 = q^2`.

Domain: `‖q‖ < 1`.  Classical relations in Ramanujan's notation, such as
`χ(q) = f(q) / f(-q^2) = φ(q) / f(q)`, i.e. `thetaChi q = eulerF (-q) / eulerF (q ^ 2)`,
are theorems about these definitions.
Totalization: that of `qPochInf`; `thetaChi 0 = 1`.
Reference: Taylor expansion `1 + q + q^3 + q^4 + q^5 + q^6 + q^7 + 2q^8 + 2q^9 + …`;
`thetaChi (1/5) = 1.2100032051692334160…`. -/
def thetaChi (q : ℂ) : ℂ :=
  qPochInf (-q) (q ^ 2)

end RamanujanLostNotebook.PartI

end


