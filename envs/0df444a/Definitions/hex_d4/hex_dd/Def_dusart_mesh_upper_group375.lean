-- Prove2me | Definitions.hex_d4.hex_dd.Def_dusart_mesh_upper_group375
-- name    : dusart_mesh_upper_group375
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:36:13.503983+00:00
-- url     : https://prove2.me/theorems/d4ddd7ac-3a50-4442-89b1-2c0d762ca631
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_48.hex_00.Def_dusart_mesh_upper_group375_part00
import Definitions.hex_f4.hex_84.Def_dusart_mesh_upper_group375_part01
import Definitions.hex_1c.hex_52.Def_dusart_mesh_upper_group375_part02
import Definitions.hex_83.hex_16.Def_dusart_mesh_upper_group375_part03
import Definitions.hex_7e.hex_44.Def_dusart_mesh_upper_group375_part04
import Definitions.hex_50.hex_87.Def_dusart_mesh_upper_group375_part05
import Definitions.hex_ce.hex_d0.Def_dusart_mesh_upper_group375_part06
import Definitions.hex_a7.hex_72.Def_dusart_mesh_upper_group375_part07
import Definitions.hex_0b.hex_78.Def_dusart_mesh_upper_group375_part08
import Definitions.hex_fa.hex_22.Def_dusart_mesh_upper_group375_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g375 : DusartNumeric.GenericSpec 4680179968 4696957184 4680117199521150 4696904906644585 := by
 intro S step compose
 exact (compose (g375_part0 S step @compose) (compose (g375_part1 S step @compose) (compose (g375_part2 S step @compose) (compose (g375_part3 S step @compose) (compose (g375_part4 S step @compose) (compose (g375_part5 S step @compose) (compose (g375_part6 S step @compose) (compose (g375_part7 S step @compose) (compose (g375_part8 S step @compose) (g375_part9 S step @compose))))))))))
end DusartFinitePlain


