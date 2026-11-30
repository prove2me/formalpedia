-- Prove2me | Definitions.hex_d5.hex_7e.Def_dusart_mesh_upper_group355
-- name    : dusart_mesh_upper_group355
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:32:42.592979+00:00
-- url     : https://prove2.me/theorems/d57e5999-1abe-49f8-a61a-99707fe3dc84
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_05.hex_84.Def_dusart_mesh_upper_group355_part00
import Definitions.hex_d3.hex_ff.Def_dusart_mesh_upper_group355_part01
import Definitions.hex_ca.hex_03.Def_dusart_mesh_upper_group355_part02
import Definitions.hex_a8.hex_47.Def_dusart_mesh_upper_group355_part03
import Definitions.hex_7b.hex_20.Def_dusart_mesh_upper_group355_part04
import Definitions.hex_5b.hex_fb.Def_dusart_mesh_upper_group355_part05
import Definitions.hex_8a.hex_7a.Def_dusart_mesh_upper_group355_part06
import Definitions.hex_de.hex_74.Def_dusart_mesh_upper_group355_part07
import Definitions.hex_24.hex_b6.Def_dusart_mesh_upper_group355_part08
import Definitions.hex_c5.hex_12.Def_dusart_mesh_upper_group355_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g355 : DusartNumeric.GenericSpec 4344635648 4361412864 4344572808735459 4361360155298708 := by
 intro S step compose
 exact (compose (g355_part0 S step @compose) (compose (g355_part1 S step @compose) (compose (g355_part2 S step @compose) (compose (g355_part3 S step @compose) (compose (g355_part4 S step @compose) (compose (g355_part5 S step @compose) (compose (g355_part6 S step @compose) (compose (g355_part7 S step @compose) (compose (g355_part8 S step @compose) (g355_part9 S step @compose))))))))))
end DusartFinitePlain


