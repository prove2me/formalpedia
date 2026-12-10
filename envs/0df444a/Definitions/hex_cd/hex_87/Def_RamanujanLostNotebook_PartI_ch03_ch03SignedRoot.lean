-- Prove2me | Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
-- name    : RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:05:49.356992+00:00
-- url     : https://prove2.me/theorems/cd87a115-8782-4b14-8d5d-74797ef0406a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03SignedRoot
-- statement:
--   Signed real cube root: positive for q>0, negative for q<0 and zero at 0.
--   This is the branch used for G(-q) in (3.3.6), p. 95; it is not the principal
--   complex cube root of a negative real number.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Signed real cube root: positive for q>0, negative for q<0 and zero at 0.
This is the branch used for G(-q) in (3.3.6), p. 95; it is not the principal
complex cube root of a negative real number. -/
def ch03SignedRoot (q : ℝ) : ℝ :=
  if q < 0 then -Real.rpow (-q) (1 / 3 : ℝ) else Real.rpow q (1 / 3 : ℝ)

end RamanujanLostNotebook.PartI

end


