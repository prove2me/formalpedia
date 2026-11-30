-- Prove2me | Definitions.hex_ac.hex_bd.Def_dusart_mesh_upper_group079
-- name    : dusart_mesh_upper_group079
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:02.967994+00:00
-- url     : https://prove2.me/theorems/acbd3305-9220-45a1-a721-f6ff94810dba
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_37.hex_b6.Def_dusart_mesh_upper_group079_part00
import Definitions.hex_21.hex_63.Def_dusart_mesh_upper_group079_part01
import Definitions.hex_99.hex_fe.Def_dusart_mesh_upper_group079_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g79 : DusartNumeric.GenericSpec 330686720 334881024 330666970911260 334862277062422 := by
 intro S step compose
 exact (compose (g79_part0 S step @compose) (compose (g79_part1 S step @compose) (g79_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g79


