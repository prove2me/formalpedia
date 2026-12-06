-- Prove2me | Definitions.hex_eb.hex_22.Def_RamanujanLostNotebook_PartI_ch15_ch15Psi
-- name    : RamanujanLostNotebook_PartI_ch15_ch15Psi
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:09:50.066614+00:00
-- url     : https://prove2.me/theorems/eb22413e-bd5c-442a-865f-179e76e5968a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 15: ch15Psi
-- statement:
--   Psi(q)=ψ(q)=∑_{n≥0}q^{n(n+1)/2}, the real restriction of the approved theta series, (15.2.3), p.328. The series converges absolutely for |q|<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15.

import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Psi(q)=ψ(q)=∑_{n≥0}q^{n(n+1)/2}, the real restriction of the approved theta series, (15.2.3), p.328. The series converges absolutely for |q|<1. -/
def ch15Psi (q : ℝ) : ℝ := (thetaPsi (q : ℂ)).re

end RamanujanLostNotebook.PartI

end


