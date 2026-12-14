-- Prove2me | Definitions.hex_f5.hex_17.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaF
-- name    : RamanujanLostNotebook_PartI_ch13_ch13ThetaF
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:22:53.037628+00:00
-- url     : https://prove2.me/theorems/f5178e9e-c802-40a9-a927-11bfa00c6941
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13ThetaF
-- statement:
--   Bilateral theta product F, distinct from the partial theta called script F
--   in Section 13.11. Its source domain is |q|<1 and a!=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Bilateral theta product F, distinct from the partial theta called script F
in Section 13.11. Its source domain is |q|<1 and a!=0. -/
def ch13ThetaF (q a : ℂ) : ℂ :=
  qPochInf (q ^ 2) (q ^ 2) * qPochInf (-a * q) (q ^ 2) *
    qPochInf (-a⁻¹ * q) (q ^ 2)

end RamanujanLostNotebook.PartI

end


