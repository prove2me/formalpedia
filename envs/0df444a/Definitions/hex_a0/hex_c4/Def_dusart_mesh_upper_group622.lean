-- Prove2me | Definitions.hex_a0.hex_c4.Def_dusart_mesh_upper_group622
-- name    : dusart_mesh_upper_group622
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:07:48.425184+00:00
-- url     : https://prove2.me/theorems/a0c4de8c-8962-48e9-aa40-20ef2e813f6e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_32.hex_cb.Def_dusart_mesh_upper_group622_part00
import Definitions.hex_13.hex_6c.Def_dusart_mesh_upper_group622_part01
import Definitions.hex_4a.hex_a0.Def_dusart_mesh_upper_group622_part02
import Definitions.hex_01.hex_eb.Def_dusart_mesh_upper_group622_part03
import Definitions.hex_13.hex_a5.Def_dusart_mesh_upper_group622_part04
import Definitions.hex_e1.hex_d9.Def_dusart_mesh_upper_group622_part05
import Definitions.hex_74.hex_ab.Def_dusart_mesh_upper_group622_part06
import Definitions.hex_f9.hex_91.Def_dusart_mesh_upper_group622_part07
import Definitions.hex_47.hex_2e.Def_dusart_mesh_upper_group622_part08
import Definitions.hex_b2.hex_ad.Def_dusart_mesh_upper_group622_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g622 : DusartNumeric.GenericSpec 8824152320 8840929536 8824060254996405 8840845726963544 := by
 intro S step compose
 exact (compose (g622_part0 S step @compose) (compose (g622_part1 S step @compose) (compose (g622_part2 S step @compose) (compose (g622_part3 S step @compose) (compose (g622_part4 S step @compose) (compose (g622_part5 S step @compose) (compose (g622_part6 S step @compose) (compose (g622_part7 S step @compose) (compose (g622_part8 S step @compose) (g622_part9 S step @compose))))))))))
end DusartFinitePlain


