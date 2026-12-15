-- Prove2me | Definitions.hex_3b.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02ClassG__3b3349
-- name    : RamanujanLostNotebook_PartI_ch02_ch02ClassG
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:56.86199+00:00
-- url     : https://prove2.me/theorems/3b3349c2-fdef-40d2-b954-0934475a165b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02ClassG
-- statement:
--   Ramanujan-Weber G_n from (2.3.4), p.66: 2^(-1/4) exp(pi sqrt(n)/24) chi(exp(-pi sqrt(n))). Theorems use n>0 rational; the definition is real-valued.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Ramanujan-Weber G_n from (2.3.4), p.66: 2^(-1/4) exp(pi sqrt(n)/24) chi(exp(-pi sqrt(n))). Theorems use n>0 rational; the definition is real-valued. -/
noncomputable def ch02ClassG (n : ℝ) : ℝ :=
  Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt n / 24) *
    (thetaChi ((Real.exp (-Real.pi * Real.sqrt n) : ℝ) : ℂ)).re

end RamanujanLostNotebook.PartI

end


