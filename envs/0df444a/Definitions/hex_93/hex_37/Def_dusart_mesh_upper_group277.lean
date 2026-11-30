-- Prove2me | Definitions.hex_93.hex_37.Def_dusart_mesh_upper_group277
-- name    : dusart_mesh_upper_group277
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:11:59.409153+00:00
-- url     : https://prove2.me/theorems/933754ad-9be8-4ae8-97e5-a3b24b990cc6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_bd.hex_e0.Def_dusart_mesh_upper_group277_part00
import Definitions.hex_83.hex_81.Def_dusart_mesh_upper_group277_part01
import Definitions.hex_32.hex_f0.Def_dusart_mesh_upper_group277_part02
import Definitions.hex_58.hex_b9.Def_dusart_mesh_upper_group277_part03
import Definitions.hex_b3.hex_69.Def_dusart_mesh_upper_group277_part04
import Definitions.hex_ea.hex_8f.Def_dusart_mesh_upper_group277_part05
import Definitions.hex_d6.hex_6b.Def_dusart_mesh_upper_group277_part06
import Definitions.hex_7e.hex_1b.Def_dusart_mesh_upper_group277_part07
import Definitions.hex_1a.hex_4c.Def_dusart_mesh_upper_group277_part08
import Definitions.hex_69.hex_aa.Def_dusart_mesh_upper_group277_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g277 : DusartNumeric.GenericSpec 3036012800 3052790016 3035947132446844 3052731016862277 := by
 intro S step compose
 exact (compose (g277_part0 S step @compose) (compose (g277_part1 S step @compose) (compose (g277_part2 S step @compose) (compose (g277_part3 S step @compose) (compose (g277_part4 S step @compose) (compose (g277_part5 S step @compose) (compose (g277_part6 S step @compose) (compose (g277_part7 S step @compose) (compose (g277_part8 S step @compose) (g277_part9 S step @compose))))))))))
end DusartFinitePlain


