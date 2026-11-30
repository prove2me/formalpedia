-- Prove2me | Definitions.hex_a7.hex_84.Def_dusart_mesh_upper_group533
-- name    : dusart_mesh_upper_group533
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:49.057665+00:00
-- url     : https://prove2.me/theorems/a78434e0-4bef-40d0-9101-5db14f179769
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d4.hex_06.Def_dusart_mesh_upper_group533_part00
import Definitions.hex_8b.hex_87.Def_dusart_mesh_upper_group533_part01
import Definitions.hex_39.hex_e4.Def_dusart_mesh_upper_group533_part02
import Definitions.hex_9f.hex_70.Def_dusart_mesh_upper_group533_part03
import Definitions.hex_5d.hex_e2.Def_dusart_mesh_upper_group533_part04
import Definitions.hex_68.hex_ac.Def_dusart_mesh_upper_group533_part05
import Definitions.hex_9f.hex_97.Def_dusart_mesh_upper_group533_part06
import Definitions.hex_15.hex_84.Def_dusart_mesh_upper_group533_part07
import Definitions.hex_ea.hex_b2.Def_dusart_mesh_upper_group533_part08
import Definitions.hex_fe.hex_b6.Def_dusart_mesh_upper_group533_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g533 : DusartNumeric.GenericSpec 7330980096 7347757312 7330894418624991 7347674755255158 := by
 intro S step compose
 exact (compose (g533_part0 S step @compose) (compose (g533_part1 S step @compose) (compose (g533_part2 S step @compose) (compose (g533_part3 S step @compose) (compose (g533_part4 S step @compose) (compose (g533_part5 S step @compose) (compose (g533_part6 S step @compose) (compose (g533_part7 S step @compose) (compose (g533_part8 S step @compose) (g533_part9 S step @compose))))))))))
end DusartFinitePlain


