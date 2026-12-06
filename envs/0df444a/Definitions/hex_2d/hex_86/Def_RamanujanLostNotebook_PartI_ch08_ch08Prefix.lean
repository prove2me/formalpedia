-- Prove2me | Definitions.hex_2d.hex_86.Def_RamanujanLostNotebook_PartI_ch08_ch08Prefix
-- name    : RamanujanLostNotebook_PartI_ch08_ch08Prefix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:01:49.968321+00:00
-- url     : https://prove2.me/theorems/2d860133-81d5-4453-88f4-8b0f399015c6
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 8: ch08Prefix
-- statement:
--   Three-term prefix printed in (8.5.3), p.214. The function phi
--   supplies one common set of constants, chosen before lambda. Higher phi
--   indices are unused because no general higher coefficient law is printed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8.

import Mathlib
import Definitions.hex_95.hex_fc.Def_RamanujanLostNotebook_PartI_ch08_ch08C0
import Definitions.hex_90.hex_8e.Def_RamanujanLostNotebook_PartI_ch08_ch08C1
import Definitions.hex_d7.hex_15.Def_RamanujanLostNotebook_PartI_ch08_ch08C2

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Three-term prefix printed in (8.5.3), p.214. The function phi
supplies one common set of constants, chosen before lambda. Higher phi
indices are unused because no general higher coefficient law is printed. -/
noncomputable def ch08Prefix (lambda : ℝ) (phi : ℕ → ℝ) (x : ℝ) : ℝ :=
  ch08C0 lambda (phi 0) + x * ch08C1 lambda (phi 0) (phi 1) +
    x ^ 2 * ch08C2 lambda (phi 0) (phi 1) (phi 2)

end RamanujanLostNotebook.PartI

end


