-- Prove2me | Definitions.hex_71.hex_ee.Def_dusart_mesh_upper_group293
-- name    : dusart_mesh_upper_group293
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:16:00.826269+00:00
-- url     : https://prove2.me/theorems/71ee72a7-2ca0-4728-9024-c2f66b821337
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_90.hex_23.Def_dusart_mesh_upper_group293_part00
import Definitions.hex_65.hex_fc.Def_dusart_mesh_upper_group293_part01
import Definitions.hex_86.hex_c4.Def_dusart_mesh_upper_group293_part02
import Definitions.hex_a4.hex_4c.Def_dusart_mesh_upper_group293_part03
import Definitions.hex_6e.hex_86.Def_dusart_mesh_upper_group293_part04
import Definitions.hex_02.hex_f8.Def_dusart_mesh_upper_group293_part05
import Definitions.hex_d3.hex_e7.Def_dusart_mesh_upper_group293_part06
import Definitions.hex_40.hex_c1.Def_dusart_mesh_upper_group293_part07
import Definitions.hex_0a.hex_3a.Def_dusart_mesh_upper_group293_part08
import Definitions.hex_45.hex_30.Def_dusart_mesh_upper_group293_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g293 : DusartNumeric.GenericSpec 3304448256 3321225472 3304376957655070 3321156695115522 := by
 intro S step compose
 exact (compose (g293_part0 S step @compose) (compose (g293_part1 S step @compose) (compose (g293_part2 S step @compose) (compose (g293_part3 S step @compose) (compose (g293_part4 S step @compose) (compose (g293_part5 S step @compose) (compose (g293_part6 S step @compose) (compose (g293_part7 S step @compose) (compose (g293_part8 S step @compose) (g293_part9 S step @compose))))))))))
end DusartFinitePlain


