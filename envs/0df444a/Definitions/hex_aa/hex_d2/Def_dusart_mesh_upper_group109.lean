-- Prove2me | Definitions.hex_aa.hex_d2.Def_dusart_mesh_upper_group109
-- name    : dusart_mesh_upper_group109
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:38.538624+00:00
-- url     : https://prove2.me/theorems/aad29b86-7165-42d9-89a1-21148487fa86
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_15.hex_59.Def_dusart_mesh_upper_group109_part00
import Definitions.hex_4a.hex_82.Def_dusart_mesh_upper_group109_part01
import Definitions.hex_43.hex_f4.Def_dusart_mesh_upper_group109_part02
import Definitions.hex_a1.hex_7c.Def_dusart_mesh_upper_group109_part03
import Definitions.hex_2b.hex_86.Def_dusart_mesh_upper_group109_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g109 : DusartNumeric.GenericSpec 511041792 519430400 511011810400810 519402657169550 := by
 intro S step compose
 exact (compose (g109_part0 S step @compose) (compose (g109_part1 S step @compose) (compose (g109_part2 S step @compose) (compose (g109_part3 S step @compose) (g109_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g109


