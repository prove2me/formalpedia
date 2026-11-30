-- Prove2me | Definitions.hex_d0.hex_75.Def_dusart_mesh_upper_group074
-- name    : dusart_mesh_upper_group074
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:49.478824+00:00
-- url     : https://prove2.me/theorems/d075fc0a-e48a-4d3a-8d0d-02ff1097d1d6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c7.hex_80.Def_dusart_mesh_upper_group074_part00
import Definitions.hex_2d.hex_0c.Def_dusart_mesh_upper_group074_part01
import Definitions.hex_44.hex_01.Def_dusart_mesh_upper_group074_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g74 : DusartNumeric.GenericSpec 309715200 313909504 309704254147871 313898415328183 := by
 intro S step compose
 exact (compose (g74_part0 S step @compose) (compose (g74_part1 S step @compose) (g74_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g74


