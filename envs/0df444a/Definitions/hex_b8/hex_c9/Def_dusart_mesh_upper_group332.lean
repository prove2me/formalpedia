-- Prove2me | Definitions.hex_b8.hex_c9.Def_dusart_mesh_upper_group332
-- name    : dusart_mesh_upper_group332
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:29:03.896638+00:00
-- url     : https://prove2.me/theorems/b8c943d8-0e8c-4340-aaa7-005e6448ce1a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e4.hex_13.Def_dusart_mesh_upper_group332_part00
import Definitions.hex_df.hex_fa.Def_dusart_mesh_upper_group332_part01
import Definitions.hex_cf.hex_86.Def_dusart_mesh_upper_group332_part02
import Definitions.hex_66.hex_42.Def_dusart_mesh_upper_group332_part03
import Definitions.hex_cb.hex_36.Def_dusart_mesh_upper_group332_part04
import Definitions.hex_e1.hex_c8.Def_dusart_mesh_upper_group332_part05
import Definitions.hex_b8.hex_1e.Def_dusart_mesh_upper_group332_part06
import Definitions.hex_e0.hex_fa.Def_dusart_mesh_upper_group332_part07
import Definitions.hex_3f.hex_ba.Def_dusart_mesh_upper_group332_part08
import Definitions.hex_46.hex_79.Def_dusart_mesh_upper_group332_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g332 : DusartNumeric.GenericSpec 3958759680 3975536896 3958718025523682 3975497088099443 := by
 intro S step compose
 exact (compose (g332_part0 S step @compose) (compose (g332_part1 S step @compose) (compose (g332_part2 S step @compose) (compose (g332_part3 S step @compose) (compose (g332_part4 S step @compose) (compose (g332_part5 S step @compose) (compose (g332_part6 S step @compose) (compose (g332_part7 S step @compose) (compose (g332_part8 S step @compose) (g332_part9 S step @compose))))))))))
end DusartFinitePlain


