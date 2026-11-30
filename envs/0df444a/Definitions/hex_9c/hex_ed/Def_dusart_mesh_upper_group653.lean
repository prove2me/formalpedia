-- Prove2me | Definitions.hex_9c.hex_ed.Def_dusart_mesh_upper_group653
-- name    : dusart_mesh_upper_group653
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:14:17.583994+00:00
-- url     : https://prove2.me/theorems/9ced3c18-9364-42ce-94b4-909f2c68bfc2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_94.hex_e5.Def_dusart_mesh_upper_group653_part00
import Definitions.hex_44.hex_35.Def_dusart_mesh_upper_group653_part01
import Definitions.hex_cd.hex_ff.Def_dusart_mesh_upper_group653_part02
import Definitions.hex_09.hex_ab.Def_dusart_mesh_upper_group653_part03
import Definitions.hex_37.hex_b2.Def_dusart_mesh_upper_group653_part04
import Definitions.hex_76.hex_89.Def_dusart_mesh_upper_group653_part05
import Definitions.hex_94.hex_9c.Def_dusart_mesh_upper_group653_part06
import Definitions.hex_08.hex_49.Def_dusart_mesh_upper_group653_part07
import Definitions.hex_e8.hex_03.Def_dusart_mesh_upper_group653_part08
import Definitions.hex_ac.hex_d1.Def_dusart_mesh_upper_group653_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g653 : DusartNumeric.GenericSpec 9344246016 9361023232 9344164654172618 9360932758300406 := by
 intro S step compose
 exact (compose (g653_part0 S step @compose) (compose (g653_part1 S step @compose) (compose (g653_part2 S step @compose) (compose (g653_part3 S step @compose) (compose (g653_part4 S step @compose) (compose (g653_part5 S step @compose) (compose (g653_part6 S step @compose) (compose (g653_part7 S step @compose) (compose (g653_part8 S step @compose) (g653_part9 S step @compose))))))))))
end DusartFinitePlain


