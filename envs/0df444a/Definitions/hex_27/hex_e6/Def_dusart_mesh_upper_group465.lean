-- Prove2me | Definitions.hex_27.hex_e6.Def_dusart_mesh_upper_group465
-- name    : dusart_mesh_upper_group465
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:38.445647+00:00
-- url     : https://prove2.me/theorems/27e623be-0909-428b-bcbb-56c4e3c1a90b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d8.hex_4b.Def_dusart_mesh_upper_group465_part00
import Definitions.hex_87.hex_8c.Def_dusart_mesh_upper_group465_part01
import Definitions.hex_81.hex_11.Def_dusart_mesh_upper_group465_part02
import Definitions.hex_d7.hex_e5.Def_dusart_mesh_upper_group465_part03
import Definitions.hex_f5.hex_6d.Def_dusart_mesh_upper_group465_part04
import Definitions.hex_3f.hex_cb.Def_dusart_mesh_upper_group465_part05
import Definitions.hex_5d.hex_ca.Def_dusart_mesh_upper_group465_part06
import Definitions.hex_70.hex_c0.Def_dusart_mesh_upper_group465_part07
import Definitions.hex_6a.hex_ea.Def_dusart_mesh_upper_group465_part08
import Definitions.hex_46.hex_62.Def_dusart_mesh_upper_group465_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g465 : DusartNumeric.GenericSpec 6190129408 6206906624 6190077577637012 6206865834885360 := by
 intro S step compose
 exact (compose (g465_part0 S step @compose) (compose (g465_part1 S step @compose) (compose (g465_part2 S step @compose) (compose (g465_part3 S step @compose) (compose (g465_part4 S step @compose) (compose (g465_part5 S step @compose) (compose (g465_part6 S step @compose) (compose (g465_part7 S step @compose) (compose (g465_part8 S step @compose) (g465_part9 S step @compose))))))))))
end DusartFinitePlain


