-- Prove2me | Definitions.hex_5c.hex_97.Def_InfoCausalityTLM_BoxP9
-- name    : InfoCausalityTLM_BoxP9
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:28.236078+00:00
-- url     : https://prove2.me/theorems/5c97593c-b320-5943-a208-d706166e21ca
-- title:
--   The box of table (9)
-- statement:
--   The behaviour $P(a,b\mid x,y)$ of table (9) (rows $xy$, columns $ab=00,01,10,11$):
--
--   | $xy\backslash ab$ | 00 | 01 | 10 | 11 |
--   |---|---|---|---|---|
--   | 00 | 3/4 | 1/20 | 0 | 1/5 |
--   | 01 | 1/2 | 3/10 | 0 | 1/5 |
--   | 10 | 3/4 | 1/20 | 0 | 1/5 |
--   | 11 | 3/10 | 1/2 | 1/5 | 0 |
--
--   **Formalization Note** `P9 a b x y` is the entry in row $xy$, column $ab$.
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eq. (9), p. 3

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box

/-!
# The box of Eq. (9)

Gachechiladze and Miklin, arXiv:2609.10508v1, Eq. (9), p. 3:

| xy \ ab | 00   | 01   | 10  | 11  |
|---------|------|------|-----|-----|
| 00      | 3/4  | 1/20 | 0   | 1/5 |
| 01      | 1/2  | 3/10 | 0   | 1/5 |
| 10      | 3/4  | 1/20 | 0   | 1/5 |
| 11      | 3/10 | 1/2  | 1/5 | 0   |
-/

namespace InfoCausalityTLM

/-- The behaviour `P(a, b | x, y)` of table (9); `P9 a b x y` is entry `[x][y][a][b]`. -/
noncomputable def P9 : Behaviour := fun a b x y =>
  (![![![![3 / 4, 1 / 20], ![0, 1 / 5]], ![![1 / 2, 3 / 10], ![0, 1 / 5]]],
     ![![![3 / 4, 1 / 20], ![0, 1 / 5]], ![![3 / 10, 1 / 2], ![1 / 5, 0]]]] :
      Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) x y a b

end InfoCausalityTLM


