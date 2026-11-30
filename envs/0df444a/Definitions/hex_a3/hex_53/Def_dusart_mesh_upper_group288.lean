-- Prove2me | Definitions.hex_a3.hex_53.Def_dusart_mesh_upper_group288
-- name    : dusart_mesh_upper_group288
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:16:43.600991+00:00
-- url     : https://prove2.me/theorems/a353f09c-e905-4a10-9c65-876a0226dcba
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d9.hex_56.Def_dusart_mesh_upper_group288_part00
import Definitions.hex_06.hex_9d.Def_dusart_mesh_upper_group288_part01
import Definitions.hex_49.hex_d5.Def_dusart_mesh_upper_group288_part02
import Definitions.hex_0d.hex_d6.Def_dusart_mesh_upper_group288_part03
import Definitions.hex_a6.hex_cf.Def_dusart_mesh_upper_group288_part04
import Definitions.hex_cd.hex_26.Def_dusart_mesh_upper_group288_part05
import Definitions.hex_0e.hex_83.Def_dusart_mesh_upper_group288_part06
import Definitions.hex_76.hex_b5.Def_dusart_mesh_upper_group288_part07
import Definitions.hex_38.hex_39.Def_dusart_mesh_upper_group288_part08
import Definitions.hex_62.hex_e3.Def_dusart_mesh_upper_group288_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g288 : DusartNumeric.GenericSpec 3220562176 3237339392 3220498643003530 3237278869397154 := by
 intro S step compose
 exact (compose (g288_part0 S step @compose) (compose (g288_part1 S step @compose) (compose (g288_part2 S step @compose) (compose (g288_part3 S step @compose) (compose (g288_part4 S step @compose) (compose (g288_part5 S step @compose) (compose (g288_part6 S step @compose) (compose (g288_part7 S step @compose) (compose (g288_part8 S step @compose) (g288_part9 S step @compose))))))))))
end DusartFinitePlain


