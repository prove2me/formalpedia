-- Prove2me | Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
-- name    : RamanujanLostNotebook_PartI_ch02_ch02T1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:14.415468+00:00
-- url     : https://prove2.me/theorems/447f944d-cdde-4ce9-abb4-be98b930a69f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02T1
-- statement:
--   t1 from (2.5.1), p.75, with q=exp(z) and coherent q^(1/6)=exp(z/6). Re(z)<0 is the domain; chi has the approved sign convention.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- t1 from (2.5.1), p.75, with q=exp(z) and coherent q^(1/6)=exp(z/6). Re(z)<0 is the domain; chi has the approved sign convention. -/
noncomputable def ch02T1 (z : ℂ) : ℂ :=
  Complex.exp (z / 6) * thetaChi (-Complex.exp z) / thetaChi (-Complex.exp (5 * z))

end RamanujanLostNotebook.PartI

end


