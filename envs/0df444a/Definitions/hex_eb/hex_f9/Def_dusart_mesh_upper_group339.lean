-- Prove2me | Definitions.hex_eb.hex_f9.Def_dusart_mesh_upper_group339
-- name    : dusart_mesh_upper_group339
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:31:57.020884+00:00
-- url     : https://prove2.me/theorems/ebf9a6e9-388e-4c68-bb42-b1a66c56f071
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d6.hex_32.Def_dusart_mesh_upper_group339_part00
import Definitions.hex_f3.hex_15.Def_dusart_mesh_upper_group339_part01
import Definitions.hex_30.hex_37.Def_dusart_mesh_upper_group339_part02
import Definitions.hex_bb.hex_c1.Def_dusart_mesh_upper_group339_part03
import Definitions.hex_ce.hex_e8.Def_dusart_mesh_upper_group339_part04
import Definitions.hex_c6.hex_e8.Def_dusart_mesh_upper_group339_part05
import Definitions.hex_b9.hex_5b.Def_dusart_mesh_upper_group339_part06
import Definitions.hex_43.hex_75.Def_dusart_mesh_upper_group339_part07
import Definitions.hex_ca.hex_dd.Def_dusart_mesh_upper_group339_part08
import Definitions.hex_e5.hex_9a.Def_dusart_mesh_upper_group339_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g339 : DusartNumeric.GenericSpec 4076200192 4092977408 4076134169088834 4092908469329160 := by
 intro S step compose
 exact (compose (g339_part0 S step @compose) (compose (g339_part1 S step @compose) (compose (g339_part2 S step @compose) (compose (g339_part3 S step @compose) (compose (g339_part4 S step @compose) (compose (g339_part5 S step @compose) (compose (g339_part6 S step @compose) (compose (g339_part7 S step @compose) (compose (g339_part8 S step @compose) (g339_part9 S step @compose))))))))))
end DusartFinitePlain


