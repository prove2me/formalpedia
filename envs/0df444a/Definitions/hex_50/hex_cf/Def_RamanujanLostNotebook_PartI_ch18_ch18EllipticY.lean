-- Prove2me | Definitions.hex_50.hex_cf.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticY
-- name    : RamanujanLostNotebook_PartI_ch18_ch18EllipticY
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:36:13.427977+00:00
-- url     : https://prove2.me/theorems/50cf336e-35df-4d17-87e6-560417fc4b54
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18EllipticY
-- statement:
--   The positive elliptic nome parameter y=π z(1-x)/z(x), printed p.399,
--   with z=₂F₁(1/2,1/2;1;x). At 0<x<1 the denominator and y are positive.
--   These properties are conclusions of the lemma statements, not premises.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib
import Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The positive elliptic nome parameter y=π z(1-x)/z(x), printed p.399,
with z=₂F₁(1/2,1/2;1;x). At 0<x<1 the denominator and y are positive.
These properties are conclusions of the lemma statements, not premises. -/
noncomputable def ch18EllipticY (x : ℝ) : ℝ :=
  Real.pi * ch18EllipticZ (1 - x) / ch18EllipticZ x

end RamanujanLostNotebook.PartI

end


