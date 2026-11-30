-- Prove2me | Definitions.hex_c3.hex_45.Def_dusart_mesh_upper_group584
-- name    : dusart_mesh_upper_group584
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:37.940152+00:00
-- url     : https://prove2.me/theorems/c3453186-6f17-46fb-ac16-ae01963d7bd2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_85.hex_ad.Def_dusart_mesh_upper_group584_part00
import Definitions.hex_28.hex_79.Def_dusart_mesh_upper_group584_part01
import Definitions.hex_4c.hex_b1.Def_dusart_mesh_upper_group584_part02
import Definitions.hex_d3.hex_a2.Def_dusart_mesh_upper_group584_part03
import Definitions.hex_b8.hex_91.Def_dusart_mesh_upper_group584_part04
import Definitions.hex_62.hex_4d.Def_dusart_mesh_upper_group584_part05
import Definitions.hex_ed.hex_b0.Def_dusart_mesh_upper_group584_part06
import Definitions.hex_2b.hex_7a.Def_dusart_mesh_upper_group584_part07
import Definitions.hex_c9.hex_34.Def_dusart_mesh_upper_group584_part08
import Definitions.hex_12.hex_f7.Def_dusart_mesh_upper_group584_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g584 : DusartNumeric.GenericSpec 8186618112 8203395328 8186513010903911 8203304132097112 := by
 intro S step compose
 exact (compose (g584_part0 S step @compose) (compose (g584_part1 S step @compose) (compose (g584_part2 S step @compose) (compose (g584_part3 S step @compose) (compose (g584_part4 S step @compose) (compose (g584_part5 S step @compose) (compose (g584_part6 S step @compose) (compose (g584_part7 S step @compose) (compose (g584_part8 S step @compose) (g584_part9 S step @compose))))))))))
end DusartFinitePlain


