-- Prove2me | Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
-- name    : RamanujanLostNotebook_PartI_ch07_ch07RLog
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:07:39.284408+00:00
-- url     : https://prove2.me/theorems/52a7dc74-c717-4d56-b57b-843340967fd2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07RLog
-- statement:
--   The logarithm of R(a,e^{-x}) divided by its positive-root leading factor; defined on a>−1/4, x>0 by the convergence/positivity conclusions.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The logarithm of R(a,e^{-x}) divided by its positive-root leading factor; defined on a>−1/4, x>0 by the convergence/positivity conclusions. -/
noncomputable def ch07RLog (a x : ℝ) : ℝ :=
  Real.log (ch07RR a x / ch07Leading a)

end RamanujanLostNotebook.PartI

end


