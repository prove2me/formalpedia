-- Prove2me | Definitions.hex_63.hex_d1.Def_dusart_mesh_upper_group560
-- name    : dusart_mesh_upper_group560
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:37.074729+00:00
-- url     : https://prove2.me/theorems/63d194c7-a99b-491b-ba57-de0cf15ee883
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_37.hex_c8.Def_dusart_mesh_upper_group560_part00
import Definitions.hex_09.hex_a1.Def_dusart_mesh_upper_group560_part01
import Definitions.hex_1b.hex_35.Def_dusart_mesh_upper_group560_part02
import Definitions.hex_d0.hex_6f.Def_dusart_mesh_upper_group560_part03
import Definitions.hex_49.hex_9f.Def_dusart_mesh_upper_group560_part04
import Definitions.hex_4d.hex_5f.Def_dusart_mesh_upper_group560_part05
import Definitions.hex_fc.hex_6b.Def_dusart_mesh_upper_group560_part06
import Definitions.hex_e5.hex_ab.Def_dusart_mesh_upper_group560_part07
import Definitions.hex_e3.hex_8b.Def_dusart_mesh_upper_group560_part08
import Definitions.hex_ed.hex_0e.Def_dusart_mesh_upper_group560_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g560 : DusartNumeric.GenericSpec 7783964928 7800742144 7783844770508928 7800612132828528 := by
 intro S step compose
 exact (compose (g560_part0 S step @compose) (compose (g560_part1 S step @compose) (compose (g560_part2 S step @compose) (compose (g560_part3 S step @compose) (compose (g560_part4 S step @compose) (compose (g560_part5 S step @compose) (compose (g560_part6 S step @compose) (compose (g560_part7 S step @compose) (compose (g560_part8 S step @compose) (g560_part9 S step @compose))))))))))
end DusartFinitePlain


