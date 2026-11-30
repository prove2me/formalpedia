-- Prove2me | Definitions.hex_0a.hex_27.Def_dusart_mesh_upper_group685
-- name    : dusart_mesh_upper_group685
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:20:20.354488+00:00
-- url     : https://prove2.me/theorems/0a278394-476a-4df3-aa1a-c0fcef92fe79
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5a.hex_bd.Def_dusart_mesh_upper_group685_part00
import Definitions.hex_39.hex_d5.Def_dusart_mesh_upper_group685_part01
import Definitions.hex_f7.hex_76.Def_dusart_mesh_upper_group685_part02
import Definitions.hex_f5.hex_29.Def_dusart_mesh_upper_group685_part03
import Definitions.hex_27.hex_a8.Def_dusart_mesh_upper_group685_part04
import Definitions.hex_4c.hex_b3.Def_dusart_mesh_upper_group685_part05
import Definitions.hex_00.hex_94.Def_dusart_mesh_upper_group685_part06
import Definitions.hex_7d.hex_8c.Def_dusart_mesh_upper_group685_part07
import Definitions.hex_cd.hex_d1.Def_dusart_mesh_upper_group685_part08
import Definitions.hex_5e.hex_bb.Def_dusart_mesh_upper_group685_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g685 : DusartNumeric.GenericSpec 9881116928 9897894144 9881059391587552 9897845153727891 := by
 intro S step compose
 exact (compose (g685_part0 S step @compose) (compose (g685_part1 S step @compose) (compose (g685_part2 S step @compose) (compose (g685_part3 S step @compose) (compose (g685_part4 S step @compose) (compose (g685_part5 S step @compose) (compose (g685_part6 S step @compose) (compose (g685_part7 S step @compose) (compose (g685_part8 S step @compose) (g685_part9 S step @compose))))))))))
end DusartFinitePlain


