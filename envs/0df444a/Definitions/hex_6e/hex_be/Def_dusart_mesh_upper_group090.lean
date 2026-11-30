-- Prove2me | Definitions.hex_6e.hex_be.Def_dusart_mesh_upper_group090
-- name    : dusart_mesh_upper_group090
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:59.360672+00:00
-- url     : https://prove2.me/theorems/6ebe71dd-24da-491f-bfad-f431fd74775d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_75.hex_b3.Def_dusart_mesh_upper_group090_part00
import Definitions.hex_3e.hex_77.Def_dusart_mesh_upper_group090_part01
import Definitions.hex_26.hex_41.Def_dusart_mesh_upper_group090_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g90 : DusartNumeric.GenericSpec 376824064 381018368 376804569509146 381007879765648 := by
 intro S step compose
 exact (compose (g90_part0 S step @compose) (compose (g90_part1 S step @compose) (g90_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g90


