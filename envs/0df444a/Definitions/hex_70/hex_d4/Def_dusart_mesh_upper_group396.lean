-- Prove2me | Definitions.hex_70.hex_d4.Def_dusart_mesh_upper_group396
-- name    : dusart_mesh_upper_group396
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:40:36.735483+00:00
-- url     : https://prove2.me/theorems/70d48a8a-7de8-442c-9f9b-2879a9e61b43
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f4.hex_b9.Def_dusart_mesh_upper_group396_part00
import Definitions.hex_9b.hex_45.Def_dusart_mesh_upper_group396_part01
import Definitions.hex_bd.hex_49.Def_dusart_mesh_upper_group396_part02
import Definitions.hex_f7.hex_33.Def_dusart_mesh_upper_group396_part03
import Definitions.hex_09.hex_3e.Def_dusart_mesh_upper_group396_part04
import Definitions.hex_f1.hex_46.Def_dusart_mesh_upper_group396_part05
import Definitions.hex_11.hex_1b.Def_dusart_mesh_upper_group396_part06
import Definitions.hex_df.hex_72.Def_dusart_mesh_upper_group396_part07
import Definitions.hex_e3.hex_76.Def_dusart_mesh_upper_group396_part08
import Definitions.hex_66.hex_43.Def_dusart_mesh_upper_group396_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g396 : DusartNumeric.GenericSpec 5032501504 5049278720 5032441043214352 5049204621078255 := by
 intro S step compose
 exact (compose (g396_part0 S step @compose) (compose (g396_part1 S step @compose) (compose (g396_part2 S step @compose) (compose (g396_part3 S step @compose) (compose (g396_part4 S step @compose) (compose (g396_part5 S step @compose) (compose (g396_part6 S step @compose) (compose (g396_part7 S step @compose) (compose (g396_part8 S step @compose) (g396_part9 S step @compose))))))))))
end DusartFinitePlain


