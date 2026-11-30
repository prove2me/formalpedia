-- Prove2me | Definitions.hex_2f.hex_7e.Def_dusart_mesh_upper_group456
-- name    : dusart_mesh_upper_group456
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:20.361815+00:00
-- url     : https://prove2.me/theorems/2f7e2b1f-d83f-4fad-8f06-06543184ad8b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_12.hex_a1.Def_dusart_mesh_upper_group456_part00
import Definitions.hex_d9.hex_f0.Def_dusart_mesh_upper_group456_part01
import Definitions.hex_70.hex_32.Def_dusart_mesh_upper_group456_part02
import Definitions.hex_a7.hex_a5.Def_dusart_mesh_upper_group456_part03
import Definitions.hex_cb.hex_f1.Def_dusart_mesh_upper_group456_part04
import Definitions.hex_db.hex_81.Def_dusart_mesh_upper_group456_part05
import Definitions.hex_ec.hex_18.Def_dusart_mesh_upper_group456_part06
import Definitions.hex_ed.hex_35.Def_dusart_mesh_upper_group456_part07
import Definitions.hex_b2.hex_8c.Def_dusart_mesh_upper_group456_part08
import Definitions.hex_21.hex_b4.Def_dusart_mesh_upper_group456_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g456 : DusartNumeric.GenericSpec 6039134464 6055911680 6039059307423534 6055822176346095 := by
 intro S step compose
 exact (compose (g456_part0 S step @compose) (compose (g456_part1 S step @compose) (compose (g456_part2 S step @compose) (compose (g456_part3 S step @compose) (compose (g456_part4 S step @compose) (compose (g456_part5 S step @compose) (compose (g456_part6 S step @compose) (compose (g456_part7 S step @compose) (compose (g456_part8 S step @compose) (g456_part9 S step @compose))))))))))
end DusartFinitePlain


