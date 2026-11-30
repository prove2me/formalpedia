-- Prove2me | Definitions.hex_cc.hex_94.Def_dusart_mesh_upper_group504
-- name    : dusart_mesh_upper_group504
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:53:25.694814+00:00
-- url     : https://prove2.me/theorems/cc94aeab-cc34-4fbb-a37c-70dead6afcb2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_78.Def_dusart_mesh_upper_group504_part00
import Definitions.hex_04.hex_50.Def_dusart_mesh_upper_group504_part01
import Definitions.hex_1f.hex_cb.Def_dusart_mesh_upper_group504_part02
import Definitions.hex_df.hex_78.Def_dusart_mesh_upper_group504_part03
import Definitions.hex_c4.hex_67.Def_dusart_mesh_upper_group504_part04
import Definitions.hex_06.hex_a7.Def_dusart_mesh_upper_group504_part05
import Definitions.hex_e7.hex_85.Def_dusart_mesh_upper_group504_part06
import Definitions.hex_ec.hex_88.Def_dusart_mesh_upper_group504_part07
import Definitions.hex_21.hex_70.Def_dusart_mesh_upper_group504_part08
import Definitions.hex_91.hex_7b.Def_dusart_mesh_upper_group504_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g504 : DusartNumeric.GenericSpec 6844440832 6861218048 6844377176576405 6861154497758265 := by
 intro S step compose
 exact (compose (g504_part0 S step @compose) (compose (g504_part1 S step @compose) (compose (g504_part2 S step @compose) (compose (g504_part3 S step @compose) (compose (g504_part4 S step @compose) (compose (g504_part5 S step @compose) (compose (g504_part6 S step @compose) (compose (g504_part7 S step @compose) (compose (g504_part8 S step @compose) (g504_part9 S step @compose))))))))))
end DusartFinitePlain


