-- Prove2me | Definitions.hex_58.hex_2f.Def_dusart_mesh_upper_group394
-- name    : dusart_mesh_upper_group394
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:38:49.63428+00:00
-- url     : https://prove2.me/theorems/582fc5e8-0f6b-49b3-98f4-e3379cd2f707
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b0.hex_c1.Def_dusart_mesh_upper_group394_part00
import Definitions.hex_13.hex_45.Def_dusart_mesh_upper_group394_part01
import Definitions.hex_6b.hex_af.Def_dusart_mesh_upper_group394_part02
import Definitions.hex_2b.hex_fe.Def_dusart_mesh_upper_group394_part03
import Definitions.hex_f0.hex_99.Def_dusart_mesh_upper_group394_part04
import Definitions.hex_62.hex_54.Def_dusart_mesh_upper_group394_part05
import Definitions.hex_82.hex_db.Def_dusart_mesh_upper_group394_part06
import Definitions.hex_d4.hex_22.Def_dusart_mesh_upper_group394_part07
import Definitions.hex_2f.hex_a7.Def_dusart_mesh_upper_group394_part08
import Definitions.hex_68.hex_2c.Def_dusart_mesh_upper_group394_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g394 : DusartNumeric.GenericSpec 4998947072 5015724288 4998863595651529 5015654636552506 := by
 intro S step compose
 exact (compose (g394_part0 S step @compose) (compose (g394_part1 S step @compose) (compose (g394_part2 S step @compose) (compose (g394_part3 S step @compose) (compose (g394_part4 S step @compose) (compose (g394_part5 S step @compose) (compose (g394_part6 S step @compose) (compose (g394_part7 S step @compose) (compose (g394_part8 S step @compose) (g394_part9 S step @compose))))))))))
end DusartFinitePlain


