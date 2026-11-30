-- Prove2me | Definitions.hex_cf.hex_74.Def_dusart_mesh_upper_group592
-- name    : dusart_mesh_upper_group592
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:00:08.116457+00:00
-- url     : https://prove2.me/theorems/cf747d73-1469-447b-92d6-a937c9577d01
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e5.hex_ba.Def_dusart_mesh_upper_group592_part00
import Definitions.hex_76.hex_97.Def_dusart_mesh_upper_group592_part01
import Definitions.hex_50.hex_97.Def_dusart_mesh_upper_group592_part02
import Definitions.hex_07.hex_e8.Def_dusart_mesh_upper_group592_part03
import Definitions.hex_76.hex_05.Def_dusart_mesh_upper_group592_part04
import Definitions.hex_9a.hex_c6.Def_dusart_mesh_upper_group592_part05
import Definitions.hex_c1.hex_78.Def_dusart_mesh_upper_group592_part06
import Definitions.hex_6f.hex_5d.Def_dusart_mesh_upper_group592_part07
import Definitions.hex_06.hex_98.Def_dusart_mesh_upper_group592_part08
import Definitions.hex_1a.hex_f3.Def_dusart_mesh_upper_group592_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g592 : DusartNumeric.GenericSpec 8320835840 8337613056 8320764150265231 8337538872567224 := by
 intro S step compose
 exact (compose (g592_part0 S step @compose) (compose (g592_part1 S step @compose) (compose (g592_part2 S step @compose) (compose (g592_part3 S step @compose) (compose (g592_part4 S step @compose) (compose (g592_part5 S step @compose) (compose (g592_part6 S step @compose) (compose (g592_part7 S step @compose) (compose (g592_part8 S step @compose) (g592_part9 S step @compose))))))))))
end DusartFinitePlain


