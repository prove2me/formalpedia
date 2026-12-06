-- Prove2me | Definitions.hex_8a.hex_76.Def_RamanujanLostNotebook_PartI_ch05_ch05TRatio
-- name    : RamanujanLostNotebook_PartI_ch05_ch05TRatio
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:52:34.722175+00:00
-- url     : https://prove2.me/theorems/8a76a8d0-20d6-4a7c-b088-f1f8262e6a97
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05TRatio
-- statement:
--   The positive real twelfth root of (k k′)/(ℓ ℓ′), defining t₃₉ in Entry 5.4.2, p.138. Its domain is 0<k,ℓ<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The positive real twelfth root of (k k′)/(ℓ ℓ′), defining t₃₉ in Entry 5.4.2, p.138. Its domain is 0<k,ℓ<1. -/
noncomputable def ch05TRatio (k l : ℝ) : ℝ :=
  Real.rpow ((k * Real.sqrt (1 - k ^ 2)) / (l * Real.sqrt (1 - l ^ 2))) (1 / 12 : ℝ)

end RamanujanLostNotebook.PartI

end


