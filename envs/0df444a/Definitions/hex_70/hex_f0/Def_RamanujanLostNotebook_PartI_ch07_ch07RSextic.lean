-- Prove2me | Definitions.hex_70.hex_f0.Def_RamanujanLostNotebook_PartI_ch07_ch07RSextic
-- name    : RamanujanLostNotebook_PartI_ch07_ch07RSextic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:57:16.798317+00:00
-- url     : https://prove2.me/theorems/70f0235e-505a-458b-94b9-b92c9c35cf18
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07RSextic
-- statement:
--   The full six-degree exponent of (7.4.10), p.194, with our sign correction. The printed degree-six display shows 976a⁶ as a separate positive summand; the actual coefficient has +976a⁶ inside the negative bracket (correction ours; the printed sign fails numerically).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_79.hex_d2.Def_RamanujanLostNotebook_PartI_ch07_ch07RPrefix

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The full six-degree exponent of (7.4.10), p.194, with our sign correction. The printed degree-six display shows 976a⁶ as a separate positive summand; the actual coefficient has +976a⁶ inside the negative bracket (correction ours; the printed sign fails numerically). -/
noncomputable def ch07RSextic (a x : ℝ) : ℝ :=
  ch07RPrefix a x -
    a * (1 - a) * (1 - 66 * a + 378 * a ^ 2 - 20 * a ^ 3) * x ^ 4 /
      (24 * Real.rpow (1 + 4 * a) (11 / 2 : ℝ)) +
    a * (1 - a) * (1 - 230 * a + 4860 * a ^ 2 - 17000 * a ^ 3 + 1984 * a ^ 4) * x ^ 5 /
      (120 * (1 + 4 * a) ^ 7) -
    a * (1 - a) *
      (1 - 726 * a + 40530 * a ^ 2 - 455740 * a ^ 3 + 1155960 * a ^ 4 -
        211776 * a ^ 5 + 976 * a ^ 6) * x ^ 6 /
      (720 * Real.rpow (1 + 4 * a) (17 / 2 : ℝ))

end RamanujanLostNotebook.PartI

end


