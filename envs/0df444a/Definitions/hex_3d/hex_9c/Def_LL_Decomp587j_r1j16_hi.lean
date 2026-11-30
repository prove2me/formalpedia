-- Prove2me | Definitions.hex_3d.hex_9c.Def_LL_Decomp587j_r1j16_hi
-- name    : LL_Decomp587j_r1j16_hi
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-18T01:17:46.171891+00:00
-- url     : https://prove2.me/theorems/3d9c11fd-815a-4d70-9ff8-c7cb7fc58e67
-- title:
--   Upper endpoints of the box for $I_{2,16}$
-- statement:
--   The vector $(100/243,100/243,100/243,100/243)\in\mathbb Q^4$, indexed by $0,\dots,3$, of upper endpoints of the box for the term $I_{2,16}$ in Table 1 row two of Wu's Lemma 5.2.

import Mathlib

namespace LL_Decomp587j

def r1j16_hi : Fin 4 → ℚ := ![(100 / 243), (100 / 243), (100 / 243), (100 / 243)]

end LL_Decomp587j


