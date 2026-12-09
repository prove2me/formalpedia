-- Prove2me | Definitions.hex_ff.hex_48.Def_RamanujanLostNotebook_PartI_ch07_ch07Residual
-- name    : RamanujanLostNotebook_PartI_ch07_ch07Residual
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:40.016341+00:00
-- url     : https://prove2.me/theorems/ff485175-8d60-4db6-98b8-1baa2b65abb4
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07Residual
-- statement:
--   Successive right-hand coefficient extraction for a Poincare expansion: start with G, subtract its right limit, and divide by x at each step. All-orders expansion claims below establish that the limits used for coefficients have their source meaning; no existence or convergence premise is assumed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Successive right-hand coefficient extraction for a Poincare expansion: start with G, subtract its right limit, and divide by x at each step. All-orders expansion claims below establish that the limits used for coefficients have their source meaning; no existence or convergence premise is assumed. -/
noncomputable def ch07Residual (G : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => G
  | n + 1 => fun x =>
      (ch07Residual G n x - Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
        (ch07Residual G n)) / x

end RamanujanLostNotebook.PartI

end


