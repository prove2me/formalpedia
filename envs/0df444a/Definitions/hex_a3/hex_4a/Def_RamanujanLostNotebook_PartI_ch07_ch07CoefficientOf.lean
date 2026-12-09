-- Prove2me | Definitions.hex_a3.hex_4a.Def_RamanujanLostNotebook_PartI_ch07_ch07CoefficientOf
-- name    : RamanujanLostNotebook_PartI_ch07_ch07CoefficientOf
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:57:10.369149+00:00
-- url     : https://prove2.me/theorems/a34ae2b8-6591-4deb-b87c-14332f1ca2a7
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07CoefficientOf
-- statement:
--   Coefficient c_n of the right-hand asymptotic expansion of G, extracted from ch07Residual. The all-orders statements establish that these limits exist; at unused functions the definition is a totalization.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_ff.hex_48.Def_RamanujanLostNotebook_PartI_ch07_ch07Residual

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Coefficient c_n of the right-hand asymptotic expansion of G, extracted from ch07Residual. The all-orders statements establish that these limits exist; at unused functions the definition is a totalization. -/
noncomputable def ch07CoefficientOf (G : ℝ → ℝ) (n : ℕ) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (ch07Residual G n)

end RamanujanLostNotebook.PartI

end


