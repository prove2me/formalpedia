-- Prove2me | Definitions.hex_a4.hex_28.Def_dusart_mesh_upper_group310
-- name    : dusart_mesh_upper_group310
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:21:18.800972+00:00
-- url     : https://prove2.me/theorems/a4284912-c879-425b-9a40-891c46196401
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d1.hex_68.Def_dusart_mesh_upper_group310_part00
import Definitions.hex_2f.hex_4e.Def_dusart_mesh_upper_group310_part01
import Definitions.hex_58.hex_df.Def_dusart_mesh_upper_group310_part02
import Definitions.hex_00.hex_e0.Def_dusart_mesh_upper_group310_part03
import Definitions.hex_91.hex_3c.Def_dusart_mesh_upper_group310_part04
import Definitions.hex_62.hex_6b.Def_dusart_mesh_upper_group310_part05
import Definitions.hex_52.hex_00.Def_dusart_mesh_upper_group310_part06
import Definitions.hex_7f.hex_b1.Def_dusart_mesh_upper_group310_part07
import Definitions.hex_ce.hex_62.Def_dusart_mesh_upper_group310_part08
import Definitions.hex_63.hex_d4.Def_dusart_mesh_upper_group310_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g310 : DusartNumeric.GenericSpec 3589660928 3606438144 3589612528997503 3606385291529080 := by
 intro S step compose
 exact (compose (g310_part0 S step @compose) (compose (g310_part1 S step @compose) (compose (g310_part2 S step @compose) (compose (g310_part3 S step @compose) (compose (g310_part4 S step @compose) (compose (g310_part5 S step @compose) (compose (g310_part6 S step @compose) (compose (g310_part7 S step @compose) (compose (g310_part8 S step @compose) (g310_part9 S step @compose))))))))))
end DusartFinitePlain


