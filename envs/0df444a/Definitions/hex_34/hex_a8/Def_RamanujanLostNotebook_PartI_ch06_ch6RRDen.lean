-- Prove2me | Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
-- name    : RamanujanLostNotebook_PartI_ch06_ch6RRDen
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:50:41.02969+00:00
-- url     : https://prove2.me/theorems/34a83bf5-90dc-45a3-b30d-32b131d23400
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6RRDen
-- statement:
--   Denominator of F(a,q), (6.6.1), p.165, with exponent n(n+1). This definition does not assert summability or nonvanishing.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Denominator of F(a,q), (6.6.1), p.165, with exponent n(n+1). This definition does not assert summability or nonvanishing. -/
noncomputable def ch6RRDen (a q : ℝ) : ℂ :=
  ∑' n : ℕ, (-(a : ℂ)) ^ n * (q : ℂ) ^ (n * (n + 1)) /
    qPoch (q : ℂ) (q : ℂ) n

end RamanujanLostNotebook.PartI

end


