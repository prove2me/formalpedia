-- Prove2me | Definitions.hex_fc.hex_b8.Def_RamanujanLostNotebook_PartI_ch14_ch14CFDen
-- name    : RamanujanLostNotebook_PartI_ch14_ch14CFDen
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:41:05.463978+00:00
-- url     : https://prove2.me/theorems/fcb8e34e-df1c-476a-91b6-153179bfcd49
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 14: ch14CFDen
-- statement:
--   The depth-N denominator beginning with q^k: D₀(k)=1 and D_{N+1}(k)=1+q^k/D_N(k+1). Thus q^(1/5)/D_N(1) is the finite continued fraction from (14.1.1), with N partial numerators.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The depth-N denominator beginning with q^k: D₀(k)=1 and D_{N+1}(k)=1+q^k/D_N(k+1). Thus q^(1/5)/D_N(1) is the finite continued fraction from (14.1.1), with N partial numerators. -/
def ch14CFDen (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | N + 1, k => 1 + q ^ k / ch14CFDen q N (k + 1)

end RamanujanLostNotebook.PartI

end


