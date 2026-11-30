-- Prove2me | Definitions.hex_7d.hex_5b.Def_dusart_mesh_upper_group285
-- name    : dusart_mesh_upper_group285
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:15:24.320986+00:00
-- url     : https://prove2.me/theorems/7d5b3f91-32ba-42a7-b5ed-23ecd7f19429
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e0.hex_12.Def_dusart_mesh_upper_group285_part00
import Definitions.hex_4b.hex_9b.Def_dusart_mesh_upper_group285_part01
import Definitions.hex_ef.hex_4d.Def_dusart_mesh_upper_group285_part02
import Definitions.hex_a8.hex_2c.Def_dusart_mesh_upper_group285_part03
import Definitions.hex_28.hex_f9.Def_dusart_mesh_upper_group285_part04
import Definitions.hex_f2.hex_c7.Def_dusart_mesh_upper_group285_part05
import Definitions.hex_9e.hex_00.Def_dusart_mesh_upper_group285_part06
import Definitions.hex_f0.hex_b0.Def_dusart_mesh_upper_group285_part07
import Definitions.hex_fc.hex_0e.Def_dusart_mesh_upper_group285_part08
import Definitions.hex_0b.hex_24.Def_dusart_mesh_upper_group285_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g285 : DusartNumeric.GenericSpec 3170230528 3187007744 3170176269936648 3186947454318594 := by
 intro S step compose
 exact (compose (g285_part0 S step @compose) (compose (g285_part1 S step @compose) (compose (g285_part2 S step @compose) (compose (g285_part3 S step @compose) (compose (g285_part4 S step @compose) (compose (g285_part5 S step @compose) (compose (g285_part6 S step @compose) (compose (g285_part7 S step @compose) (compose (g285_part8 S step @compose) (g285_part9 S step @compose))))))))))
end DusartFinitePlain


