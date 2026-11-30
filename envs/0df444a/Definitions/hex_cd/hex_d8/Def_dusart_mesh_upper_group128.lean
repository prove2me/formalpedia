-- Prove2me | Definitions.hex_cd.hex_d8.Def_dusart_mesh_upper_group128
-- name    : dusart_mesh_upper_group128
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:51.880912+00:00
-- url     : https://prove2.me/theorems/cdd82958-47df-483f-b1e3-3134d359402c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b3.hex_74.Def_dusart_mesh_upper_group128_part00
import Definitions.hex_9e.hex_87.Def_dusart_mesh_upper_group128_part01
import Definitions.hex_f8.hex_67.Def_dusart_mesh_upper_group128_part02
import Definitions.hex_8c.hex_87.Def_dusart_mesh_upper_group128_part03
import Definitions.hex_2f.hex_c5.Def_dusart_mesh_upper_group128_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g128 : DusartNumeric.GenericSpec 670425344 678813952 670406278061887 678788959008559 := by
 intro S step compose
 exact (compose (g128_part0 S step @compose) (compose (g128_part1 S step @compose) (compose (g128_part2 S step @compose) (compose (g128_part3 S step @compose) (g128_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g128


