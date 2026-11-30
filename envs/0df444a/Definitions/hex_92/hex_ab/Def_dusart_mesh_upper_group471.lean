-- Prove2me | Definitions.hex_92.hex_ab.Def_dusart_mesh_upper_group471
-- name    : dusart_mesh_upper_group471
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:51:32.998269+00:00
-- url     : https://prove2.me/theorems/92ab95e6-fec8-4cd8-98d6-340644f3275f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2f.hex_c7.Def_dusart_mesh_upper_group471_part00
import Definitions.hex_c6.hex_e1.Def_dusart_mesh_upper_group471_part01
import Definitions.hex_4a.hex_1d.Def_dusart_mesh_upper_group471_part02
import Definitions.hex_3f.hex_05.Def_dusart_mesh_upper_group471_part03
import Definitions.hex_87.hex_a8.Def_dusart_mesh_upper_group471_part04
import Definitions.hex_3f.hex_3a.Def_dusart_mesh_upper_group471_part05
import Definitions.hex_ec.hex_7a.Def_dusart_mesh_upper_group471_part06
import Definitions.hex_5a.hex_79.Def_dusart_mesh_upper_group471_part07
import Definitions.hex_41.hex_50.Def_dusart_mesh_upper_group471_part08
import Definitions.hex_31.hex_b5.Def_dusart_mesh_upper_group471_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g471 : DusartNumeric.GenericSpec 6290792704 6307569920 6290748202129363 6307532163252222 := by
 intro S step compose
 exact (compose (g471_part0 S step @compose) (compose (g471_part1 S step @compose) (compose (g471_part2 S step @compose) (compose (g471_part3 S step @compose) (compose (g471_part4 S step @compose) (compose (g471_part5 S step @compose) (compose (g471_part6 S step @compose) (compose (g471_part7 S step @compose) (compose (g471_part8 S step @compose) (g471_part9 S step @compose))))))))))
end DusartFinitePlain


