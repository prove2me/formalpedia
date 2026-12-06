-- Prove2me | Definitions.hex_45.hex_38.Def_RamanujanLostNotebook_PartI_ch14_ch14R
-- name    : RamanujanLostNotebook_PartI_ch14_ch14R
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:42:06.297092+00:00
-- url     : https://prove2.me/theorems/45380f91-eba5-4fac-886d-7e47c1fce24c
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 14: ch14R
-- statement:
--   The Rogers–Ramanujan value on 0≤q<1, represented by q^(1/5) H(q)/G(q), with the positive real fifth root. G and H are the approved shared series. Statements using R also assert convergence of the actual finite continued fractions, so the quotient is not an unconnected surrogate. R(0)=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14.

import Mathlib
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The Rogers–Ramanujan value on 0≤q<1, represented by q^(1/5) H(q)/G(q), with the positive real fifth root. G and H are the approved shared series. Statements using R also assert convergence of the actual finite continued fractions, so the quotient is not an unconnected surrogate. R(0)=0. -/
noncomputable def ch14R (q : ℝ) : ℝ :=
  Real.rpow q (1 / 5 : ℝ) * (rrH (q : ℂ)).re / (rrG (q : ℂ)).re

end RamanujanLostNotebook.PartI

end


