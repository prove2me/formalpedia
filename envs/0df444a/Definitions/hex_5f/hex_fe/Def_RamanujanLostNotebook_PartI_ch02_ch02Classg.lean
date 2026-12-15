-- Prove2me | Definitions.hex_5f.hex_fe.Def_RamanujanLostNotebook_PartI_ch02_ch02Classg
-- name    : RamanujanLostNotebook_PartI_ch02_ch02Classg
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:14.497975+00:00
-- url     : https://prove2.me/theorems/5ffe8bf9-b7a3-402a-8a20-0f47278ea7d2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02Classg
-- statement:
--   Lower-case class invariant g_n from (2.3.4), with chi(-exp(-pi sqrt(n))); n>0 in every use. It is a different object from the Rogers-Ramanujan series G.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Lower-case class invariant g_n from (2.3.4), with chi(-exp(-pi sqrt(n))); n>0 in every use. It is a different object from the Rogers-Ramanujan series G. -/
noncomputable def ch02Classg (n : ℝ) : ℝ :=
  Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt n / 24) *
    (thetaChi (-((Real.exp (-Real.pi * Real.sqrt n) : ℝ) : ℂ))).re

end RamanujanLostNotebook.PartI

end


