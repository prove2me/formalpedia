-- Prove2me | Definitions.hex_d0.hex_77.Def_RamanujanLostNotebook_PartII_ch03_ch03F
-- name    : RamanujanLostNotebook_PartII_ch03_ch03F
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:29:14.251539+00:00
-- url     : https://prove2.me/theorems/d0773be5-4148-4e42-b2de-83062c4db351
-- title:
--   Ramanujan's Lost Notebook Part II, Ch. 3: ch03F
-- statement:
--   Bilateral theta notation used in Entry 3.3.3, printed p.57 / PDF p.66,
--   equation (3.3.6): `F(x,y) = ∑_{z∈ℤ} x^(z²)y^z`. Its series represents the
--   book's function on the stated convergent parameter domain.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartII

/-- Bilateral theta notation used in Entry 3.3.3, printed p.57 / PDF p.66,
equation (3.3.6): `F(x,y) = ∑_{z∈ℤ} x^(z²)y^z`. Its series represents the
book's function on the stated convergent parameter domain. -/
def ch03F (x y : ℂ) : ℂ :=
  ∑' z : ℤ, x ^ (z ^ 2) * y ^ z

end RamanujanLostNotebook.PartII

end


