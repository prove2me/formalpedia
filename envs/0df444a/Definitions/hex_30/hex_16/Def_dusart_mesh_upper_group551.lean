-- Prove2me | Definitions.hex_30.hex_16.Def_dusart_mesh_upper_group551
-- name    : dusart_mesh_upper_group551
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:08.638085+00:00
-- url     : https://prove2.me/theorems/3016a96e-c875-4b71-812b-b4ef8e85e5f7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b5.hex_2c.Def_dusart_mesh_upper_group551_part00
import Definitions.hex_64.hex_2d.Def_dusart_mesh_upper_group551_part01
import Definitions.hex_8d.hex_67.Def_dusart_mesh_upper_group551_part02
import Definitions.hex_cb.hex_b7.Def_dusart_mesh_upper_group551_part03
import Definitions.hex_26.hex_c2.Def_dusart_mesh_upper_group551_part04
import Definitions.hex_47.hex_94.Def_dusart_mesh_upper_group551_part05
import Definitions.hex_e6.hex_2b.Def_dusart_mesh_upper_group551_part06
import Definitions.hex_76.hex_d8.Def_dusart_mesh_upper_group551_part07
import Definitions.hex_fc.hex_17.Def_dusart_mesh_upper_group551_part08
import Definitions.hex_47.hex_40.Def_dusart_mesh_upper_group551_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g551 : DusartNumeric.GenericSpec 7632969984 7649747200 7632859028840772 7649627870196018 := by
 intro S step compose
 exact (compose (g551_part0 S step @compose) (compose (g551_part1 S step @compose) (compose (g551_part2 S step @compose) (compose (g551_part3 S step @compose) (compose (g551_part4 S step @compose) (compose (g551_part5 S step @compose) (compose (g551_part6 S step @compose) (compose (g551_part7 S step @compose) (compose (g551_part8 S step @compose) (g551_part9 S step @compose))))))))))
end DusartFinitePlain


