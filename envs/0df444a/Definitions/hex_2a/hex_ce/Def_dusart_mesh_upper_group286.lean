-- Prove2me | Definitions.hex_2a.hex_ce.Def_dusart_mesh_upper_group286
-- name    : dusart_mesh_upper_group286
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:13:43.005708+00:00
-- url     : https://prove2.me/theorems/2acec658-30aa-4311-bc09-876e58af0e79
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2e.hex_5a.Def_dusart_mesh_upper_group286_part00
import Definitions.hex_5c.hex_ac.Def_dusart_mesh_upper_group286_part01
import Definitions.hex_8e.hex_18.Def_dusart_mesh_upper_group286_part02
import Definitions.hex_97.hex_70.Def_dusart_mesh_upper_group286_part03
import Definitions.hex_66.hex_d6.Def_dusart_mesh_upper_group286_part04
import Definitions.hex_17.hex_da.Def_dusart_mesh_upper_group286_part05
import Definitions.hex_f9.hex_bb.Def_dusart_mesh_upper_group286_part06
import Definitions.hex_90.hex_ca.Def_dusart_mesh_upper_group286_part07
import Definitions.hex_cb.hex_07.Def_dusart_mesh_upper_group286_part08
import Definitions.hex_a8.hex_4f.Def_dusart_mesh_upper_group286_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g286 : DusartNumeric.GenericSpec 3187007744 3203784960 3186947454318594 3203725715833124 := by
 intro S step compose
 exact (compose (g286_part0 S step @compose) (compose (g286_part1 S step @compose) (compose (g286_part2 S step @compose) (compose (g286_part3 S step @compose) (compose (g286_part4 S step @compose) (compose (g286_part5 S step @compose) (compose (g286_part6 S step @compose) (compose (g286_part7 S step @compose) (compose (g286_part8 S step @compose) (g286_part9 S step @compose))))))))))
end DusartFinitePlain


