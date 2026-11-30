-- Prove2me | Definitions.hex_64.hex_c4.Def_dusart_mesh_upper_group084
-- name    : dusart_mesh_upper_group084
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:58.543228+00:00
-- url     : https://prove2.me/theorems/64c48aa9-ba0f-4242-b18e-2f93bb332589
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_41.hex_14.Def_dusart_mesh_upper_group084_part00
import Definitions.hex_45.hex_0a.Def_dusart_mesh_upper_group084_part01
import Definitions.hex_4c.hex_44.Def_dusart_mesh_upper_group084_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g84 : DusartNumeric.GenericSpec 351658240 355852544 351638828849777 355834208350027 := by
 intro S step compose
 exact (compose (g84_part0 S step @compose) (compose (g84_part1 S step @compose) (g84_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g84


