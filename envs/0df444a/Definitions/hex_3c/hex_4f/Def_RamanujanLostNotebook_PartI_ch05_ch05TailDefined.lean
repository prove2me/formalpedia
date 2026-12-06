-- Prove2me | Definitions.hex_3c.hex_4f.Def_RamanujanLostNotebook_PartI_ch05_ch05TailDefined
-- name    : RamanujanLostNotebook_PartI_ch05_ch05TailDefined
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:55:14.50612+00:00
-- url     : https://prove2.me/theorems/3c4f60ac-b185-43a3-9c5e-976fe8666aaa
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05TailDefined
-- statement:
--   Every nested divisor in ch05Tail is nonzero. This is the ordinary finite-fraction domain, including the final 1+η, rather than Lean totalized division.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_5b.hex_c8.Def_RamanujanLostNotebook_PartI_ch05_ch05Tail

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Every nested divisor in ch05Tail is nonzero. This is the ordinary finite-fraction domain, including the final 1+η, rather than Lean totalized division. -/
def ch05TailDefined (q eta : ℂ) : ℕ → ℂ → Prop
  | 0, _ => 1 + eta ≠ 0
  | n + 1, a => ch05TailDefined q eta n (a * q) ∧
      1 + a * q * ch05Tail q eta n (a * q) ≠ 0

end RamanujanLostNotebook.PartI

end


