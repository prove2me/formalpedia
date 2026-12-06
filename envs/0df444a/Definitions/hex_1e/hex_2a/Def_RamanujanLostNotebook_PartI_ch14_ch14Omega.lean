-- Prove2me | Definitions.hex_1e.hex_2a.Def_RamanujanLostNotebook_PartI_ch14_ch14Omega
-- name    : RamanujanLostNotebook_PartI_ch14_ch14Omega
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:41:43.679178+00:00
-- url     : https://prove2.me/theorems/1e2acb8c-8904-47dd-a4c6-7022b627a75b
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 14: ch14Omega
-- statement:
--   The primitive cubic root ω=exp(2πi/3), printed p.322. Its square is the conjugate root used in Entry 14.3.7.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The primitive cubic root ω=exp(2πi/3), printed p.322. Its square is the conjugate root used in Entry 14.3.7. -/
noncomputable def ch14Omega : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

end RamanujanLostNotebook.PartI

end


