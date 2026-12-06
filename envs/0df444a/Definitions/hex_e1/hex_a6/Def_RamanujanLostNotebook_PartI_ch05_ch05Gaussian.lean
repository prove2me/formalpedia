-- Prove2me | Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
-- name    : RamanujanLostNotebook_PartI_ch05_ch05Gaussian
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:50:47.536652+00:00
-- url     : https://prove2.me/theorems/e1a64cfe-3965-4c18-a4a9-1a1d41ed5a89
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05Gaussian
-- statement:
--   The Gaussian polynomial [n,k]q of (5.3.2), p.134. Pascal recursion gives its polynomial extension at roots of unity; at nonsingular q it equals (q;q)ₙ/((q;q)ₖ(q;q)ₙ₋ₖ). It is 0 for k>n. This avoids 0/0 in the printed quotient.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The Gaussian polynomial [n,k]q of (5.3.2), p.134. Pascal recursion gives its polynomial extension at roots of unity; at nonsingular q it equals (q;q)ₙ/((q;q)ₖ(q;q)ₙ₋ₖ). It is 0 for k>n. This avoids 0/0 in the printed quotient. -/
def ch05Gaussian (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch05Gaussian q n k + q ^ (k + 1) * ch05Gaussian q n (k + 1)

end RamanujanLostNotebook.PartI

end


