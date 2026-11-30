-- Prove2me | Definitions.hex_8a.hex_96.Def_dusart_mesh_upper_group410
-- name    : dusart_mesh_upper_group410
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:41:24.493699+00:00
-- url     : https://prove2.me/theorems/8a96d362-d6db-428c-9c2a-570c9bc24ecf
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_cb.hex_74.Def_dusart_mesh_upper_group410_part00
import Definitions.hex_c1.hex_70.Def_dusart_mesh_upper_group410_part01
import Definitions.hex_e6.hex_db.Def_dusart_mesh_upper_group410_part02
import Definitions.hex_71.hex_03.Def_dusart_mesh_upper_group410_part03
import Definitions.hex_4c.hex_7a.Def_dusart_mesh_upper_group410_part04
import Definitions.hex_86.hex_32.Def_dusart_mesh_upper_group410_part05
import Definitions.hex_1b.hex_fc.Def_dusart_mesh_upper_group410_part06
import Definitions.hex_13.hex_fd.Def_dusart_mesh_upper_group410_part07
import Definitions.hex_64.hex_02.Def_dusart_mesh_upper_group410_part08
import Definitions.hex_d5.hex_6d.Def_dusart_mesh_upper_group410_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g410 : DusartNumeric.GenericSpec 5267382528 5284159744 5267313562107754 5284093851512139 := by
 intro S step compose
 exact (compose (g410_part0 S step @compose) (compose (g410_part1 S step @compose) (compose (g410_part2 S step @compose) (compose (g410_part3 S step @compose) (compose (g410_part4 S step @compose) (compose (g410_part5 S step @compose) (compose (g410_part6 S step @compose) (compose (g410_part7 S step @compose) (compose (g410_part8 S step @compose) (g410_part9 S step @compose))))))))))
end DusartFinitePlain


