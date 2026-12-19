-- Prove2me | Definitions.hex_78.hex_12.Def_HexagonJointPositions
-- name    : HexagonJointPositions
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-19T09:54:23.628754+00:00
-- url     : https://prove2.me/theorems/78123429-728a-5360-82b8-d5a86b874bad
-- title:
--   Explicit admissible 35-tuple of diameter 158
-- statement:
--   The fixed $35$-tuple of offsets $(0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158)$ from Song–Yue, hexagon:2612.02650v1 (`def:joint_positions`, Definition 5.88). It is admissible and has diameter $158$; two primes in a translate of it differ by at most $158$.
-- source:
--   Song and Yue, hexagon:2612.02650v1, 2026, https://hexagonmath.org/2612.02650v1 — Definition 5.88, def:joint_positions.

import Mathlib

namespace BoundedPrimeGap

/-- The explicit admissible 35-tuple of diameter 158 from Song--Yue, hexagon:2612.02650v1, def:joint_positions. -/
def jointPositions : Fin 35 → ℕ :=
  ![0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,
    78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156,158]

end BoundedPrimeGap


