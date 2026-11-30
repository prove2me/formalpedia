-- Prove2me | Definitions.hex_3d.hex_f7.Def_dusart_mesh_upper_group083
-- name    : dusart_mesh_upper_group083
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:04.448745+00:00
-- url     : https://prove2.me/theorems/3df72c47-440f-4ce9-a1d4-a788f867a394
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_82.hex_0c.Def_dusart_mesh_upper_group083_part00
import Definitions.hex_01.hex_7c.Def_dusart_mesh_upper_group083_part01
import Definitions.hex_33.hex_a7.Def_dusart_mesh_upper_group083_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g83 : DusartNumeric.GenericSpec 347463936 351658240 347446089484350 351638828849777 := by
 intro S step compose
 exact (compose (g83_part0 S step @compose) (compose (g83_part1 S step @compose) (g83_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g83


