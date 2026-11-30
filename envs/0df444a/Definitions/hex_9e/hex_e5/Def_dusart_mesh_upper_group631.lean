-- Prove2me | Definitions.hex_9e.hex_e5.Def_dusart_mesh_upper_group631
-- name    : dusart_mesh_upper_group631
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:06:18.909311+00:00
-- url     : https://prove2.me/theorems/9ee5dd43-272c-4df5-8b8b-2c328cede38c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b7.hex_52.Def_dusart_mesh_upper_group631_part00
import Definitions.hex_9c.hex_2b.Def_dusart_mesh_upper_group631_part01
import Definitions.hex_ec.hex_75.Def_dusart_mesh_upper_group631_part02
import Definitions.hex_e5.hex_b3.Def_dusart_mesh_upper_group631_part03
import Definitions.hex_e5.hex_7d.Def_dusart_mesh_upper_group631_part04
import Definitions.hex_c1.hex_37.Def_dusart_mesh_upper_group631_part05
import Definitions.hex_cf.hex_79.Def_dusart_mesh_upper_group631_part06
import Definitions.hex_23.hex_1e.Def_dusart_mesh_upper_group631_part07
import Definitions.hex_61.hex_e2.Def_dusart_mesh_upper_group631_part08
import Definitions.hex_14.hex_ca.Def_dusart_mesh_upper_group631_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g631 : DusartNumeric.GenericSpec 8975147264 8991924480 8975048488146620 8991830707884628 := by
 intro S step compose
 exact (compose (g631_part0 S step @compose) (compose (g631_part1 S step @compose) (compose (g631_part2 S step @compose) (compose (g631_part3 S step @compose) (compose (g631_part4 S step @compose) (compose (g631_part5 S step @compose) (compose (g631_part6 S step @compose) (compose (g631_part7 S step @compose) (compose (g631_part8 S step @compose) (g631_part9 S step @compose))))))))))
end DusartFinitePlain


