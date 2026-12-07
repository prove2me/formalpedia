-- Prove2me | Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
-- name    : RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:33:13.289992+00:00
-- url     : https://prove2.me/theorems/171e0986-f1cf-4eb7-a147-48975447f306
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18CubicTheta
-- statement:
--   The cubic theta series a(q), printed p.402: all ordered integer pairs
--   contribute q^(m²+mn+n²). Its analytic domain is ‖q‖<1; natural powers are
--   obtained from the nonnegative integral quadratic form.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The cubic theta series a(q), printed p.402: all ordered integer pairs
contribute q^(m²+mn+n²). Its analytic domain is ‖q‖<1; natural powers are
obtained from the nonnegative integral quadratic form. -/
noncomputable def ch18CubicTheta (q : ℂ) : ℂ :=
  ∑' v : ℤ × ℤ, q ^ (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2).toNat

end RamanujanLostNotebook.PartI

end


