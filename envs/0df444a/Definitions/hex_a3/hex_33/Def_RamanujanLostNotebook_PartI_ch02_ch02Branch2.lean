-- Prove2me | Definitions.hex_a3.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch2
-- name    : RamanujanLostNotebook_PartI_ch02_ch02Branch2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:28:56.788463+00:00
-- url     : https://prove2.me/theorems/a3331112-c03b-4138-ae43-f8683914c31a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02Branch2
-- statement:
--   Sign for Theorem 2.5.1(iv) and Entry 2.6.1 on real 0<q<1. The switch exp(-pi sqrt(2)) is our proposed correction; at it the relevant radical vanishes. No complex branch is defined.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Sign for Theorem 2.5.1(iv) and Entry 2.6.1 on real 0<q<1. The switch exp(-pi sqrt(2)) is our proposed correction; at it the relevant radical vanishes. No complex branch is defined. -/
noncomputable def ch02Branch2 (q : ℝ) : ℝ :=
  if q ≤ Real.exp (-Real.pi * Real.sqrt 2) then 1 else -1

end RamanujanLostNotebook.PartI

end


