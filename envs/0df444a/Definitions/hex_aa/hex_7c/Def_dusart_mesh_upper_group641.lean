-- Prove2me | Definitions.hex_aa.hex_7c.Def_dusart_mesh_upper_group641
-- name    : dusart_mesh_upper_group641
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:09:34.625552+00:00
-- url     : https://prove2.me/theorems/aa7c28f4-3319-41b1-9e16-1d99bf3ac5c7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_24.hex_c6.Def_dusart_mesh_upper_group641_part00
import Definitions.hex_59.hex_49.Def_dusart_mesh_upper_group641_part01
import Definitions.hex_f7.hex_8c.Def_dusart_mesh_upper_group641_part02
import Definitions.hex_ad.hex_d4.Def_dusart_mesh_upper_group641_part03
import Definitions.hex_72.hex_2b.Def_dusart_mesh_upper_group641_part04
import Definitions.hex_ad.hex_e2.Def_dusart_mesh_upper_group641_part05
import Definitions.hex_07.hex_9e.Def_dusart_mesh_upper_group641_part06
import Definitions.hex_b5.hex_6d.Def_dusart_mesh_upper_group641_part07
import Definitions.hex_f9.hex_6d.Def_dusart_mesh_upper_group641_part08
import Definitions.hex_bf.hex_78.Def_dusart_mesh_upper_group641_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g641 : DusartNumeric.GenericSpec 9142919424 9159696640 9142827759680144 9159595659876311 := by
 intro S step compose
 exact (compose (g641_part0 S step @compose) (compose (g641_part1 S step @compose) (compose (g641_part2 S step @compose) (compose (g641_part3 S step @compose) (compose (g641_part4 S step @compose) (compose (g641_part5 S step @compose) (compose (g641_part6 S step @compose) (compose (g641_part7 S step @compose) (compose (g641_part8 S step @compose) (g641_part9 S step @compose))))))))))
end DusartFinitePlain


