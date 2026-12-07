-- Prove2me | Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
-- name    : RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:13:11.814851+00:00
-- url     : https://prove2.me/theorems/e0070fe9-ce41-4df7-86aa-80519a24880f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 1: ch1SquareRoot
-- statement:
--   Principal complex square root, expressed using the complex exponent 1/2.
--   This root has the usual negative-real branch cut; factorwise roots below are
--   used only on right-half-plane factors. Section 1.10 uses principal radicals.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Principal complex square root, expressed using the complex exponent 1/2.
This root has the usual negative-real branch cut; factorwise roots below are
used only on right-half-plane factors. Section 1.10 uses principal radicals. -/
noncomputable def ch1SquareRoot (z : ℂ) : ℂ :=
  z ^ (1 / 2 : ℂ)

end RamanujanLostNotebook.PartI

end


