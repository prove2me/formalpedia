-- Prove2me | Definitions.hex_dd.hex_82.Def_RamanujanLostNotebook_PartI_ch05_ch05CubeContract
-- name    : RamanujanLostNotebook_PartI_ch05_ch05CubeContract
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:51:47.675667+00:00
-- url     : https://prove2.me/theorems/dd82b05f-000d-410b-a826-554a24fb73f8
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05CubeContract
-- statement:
--   Partial numerators after the leading 1 on the right of (5.5.7): ω,−1,−1,… . Partial denominators are 1+aⱼ.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Partial numerators after the leading 1 on the right of (5.5.7): ω,−1,−1,… . Partial denominators are 1+aⱼ. -/
def ch05CubeContract (omega : ℂ) (k : ℕ) : ℂ :=
  if k ≤ 1 then omega else -1

end RamanujanLostNotebook.PartI

end


