-- Prove2me | Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
-- name    : RamanujanLostNotebook_PartI_ch07_ch07RR
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:03:38.193466+00:00
-- url     : https://prove2.me/theorems/48b54265-af59-4d73-a9e7-4d657c9de0c4
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07RR
-- statement:
--   The real limit of R(a,e^{-x}) finite convergents. The accompanying theorems assert convergence and positivity for a>−1/4, x>0; limUnder is not used to assert a value without convergence.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The real limit of R(a,e^{-x}) finite convergents. The accompanying theorems assert convergence and positivity for a>−1/4, x>0; limUnder is not used to assert a value without convergence. -/
noncomputable def ch07RR (a x : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun N : ℕ =>
    (ch07Convergent (ch07RRNumerator a x) (fun _ => 1) N).re)

end RamanujanLostNotebook.PartI

end


