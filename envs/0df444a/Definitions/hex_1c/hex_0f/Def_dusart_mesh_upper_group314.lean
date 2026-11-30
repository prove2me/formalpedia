-- Prove2me | Definitions.hex_1c.hex_0f.Def_dusart_mesh_upper_group314
-- name    : dusart_mesh_upper_group314
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:22:27.745043+00:00
-- url     : https://prove2.me/theorems/1c0fc618-f07c-44bb-b75d-7fd57a3e9c29
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f2.hex_17.Def_dusart_mesh_upper_group314_part00
import Definitions.hex_3c.hex_10.Def_dusart_mesh_upper_group314_part01
import Definitions.hex_82.hex_6a.Def_dusart_mesh_upper_group314_part02
import Definitions.hex_70.hex_03.Def_dusart_mesh_upper_group314_part03
import Definitions.hex_9d.hex_2c.Def_dusart_mesh_upper_group314_part04
import Definitions.hex_6a.hex_42.Def_dusart_mesh_upper_group314_part05
import Definitions.hex_2a.hex_34.Def_dusart_mesh_upper_group314_part06
import Definitions.hex_5d.hex_95.Def_dusart_mesh_upper_group314_part07
import Definitions.hex_11.hex_89.Def_dusart_mesh_upper_group314_part08
import Definitions.hex_f6.hex_13.Def_dusart_mesh_upper_group314_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g314 : DusartNumeric.GenericSpec 3656769792 3673547008 3656730622796163 3673509455822833 := by
 intro S step compose
 exact (compose (g314_part0 S step @compose) (compose (g314_part1 S step @compose) (compose (g314_part2 S step @compose) (compose (g314_part3 S step @compose) (compose (g314_part4 S step @compose) (compose (g314_part5 S step @compose) (compose (g314_part6 S step @compose) (compose (g314_part7 S step @compose) (compose (g314_part8 S step @compose) (g314_part9 S step @compose))))))))))
end DusartFinitePlain


