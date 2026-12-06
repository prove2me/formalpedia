-- Prove2me | Definitions.hex_8e.hex_bd.Def_RamanujanLostNotebook_PartI_ch13_ch13Correction
-- name    : RamanujanLostNotebook_PartI_ch13_ch13Correction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:30:49.851079+00:00
-- url     : https://prove2.me/theorems/8ebd7d43-3ca1-427b-83d0-169013c18d26
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13Correction
-- statement:
--   The complete denominator correction in (13.11.5), defined by the actual indexed
--   partial-theta zero. This fixes the omitted higher corrections; the theorem separately
--   asserts the first two tail-ratio terms and the precision justified by the proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The complete denominator correction in (13.11.5), defined by the actual indexed
partial-theta zero. This fixes the omitted higher corrections; the theorem separately
asserts the first two tail-ratio terms and the precision justified by the proof. -/
def ch13Correction (q : ℝ) (N : ℕ) : ℂ :=
  ((-(q ^ (2 * N - 1))⁻¹ / ch13PartialRoot q N : ℝ) : ℂ) - 1

end RamanujanLostNotebook.PartI

end


