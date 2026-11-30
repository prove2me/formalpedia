-- Prove2me | Definitions.hex_0a.hex_a8.Def_dusart_mesh_upper_group547
-- name    : dusart_mesh_upper_group547
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:57:27.269483+00:00
-- url     : https://prove2.me/theorems/0aa80b4c-f801-4ef3-8e44-fb4642ffef82
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2c.hex_3d.Def_dusart_mesh_upper_group547_part00
import Definitions.hex_74.hex_f9.Def_dusart_mesh_upper_group547_part01
import Definitions.hex_75.hex_bb.Def_dusart_mesh_upper_group547_part02
import Definitions.hex_1b.hex_23.Def_dusart_mesh_upper_group547_part03
import Definitions.hex_92.hex_8d.Def_dusart_mesh_upper_group547_part04
import Definitions.hex_14.hex_21.Def_dusart_mesh_upper_group547_part05
import Definitions.hex_48.hex_69.Def_dusart_mesh_upper_group547_part06
import Definitions.hex_76.hex_f1.Def_dusart_mesh_upper_group547_part07
import Definitions.hex_15.hex_bb.Def_dusart_mesh_upper_group547_part08
import Definitions.hex_b9.hex_c7.Def_dusart_mesh_upper_group547_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g547 : DusartNumeric.GenericSpec 7565861120 7582638336 7565778186345232 7582535886961901 := by
 intro S step compose
 exact (compose (g547_part0 S step @compose) (compose (g547_part1 S step @compose) (compose (g547_part2 S step @compose) (compose (g547_part3 S step @compose) (compose (g547_part4 S step @compose) (compose (g547_part5 S step @compose) (compose (g547_part6 S step @compose) (compose (g547_part7 S step @compose) (compose (g547_part8 S step @compose) (g547_part9 S step @compose))))))))))
end DusartFinitePlain


