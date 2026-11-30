-- Prove2me | Definitions.hex_51.hex_46.Def_dusart_mesh_upper_group397
-- name    : dusart_mesh_upper_group397
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:40:35.681908+00:00
-- url     : https://prove2.me/theorems/514610a6-63e1-40d0-8432-b5a239a03fc3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_31.hex_6a.Def_dusart_mesh_upper_group397_part00
import Definitions.hex_87.hex_43.Def_dusart_mesh_upper_group397_part01
import Definitions.hex_e9.hex_7e.Def_dusart_mesh_upper_group397_part02
import Definitions.hex_90.hex_fc.Def_dusart_mesh_upper_group397_part03
import Definitions.hex_7e.hex_31.Def_dusart_mesh_upper_group397_part04
import Definitions.hex_56.hex_cc.Def_dusart_mesh_upper_group397_part05
import Definitions.hex_1e.hex_43.Def_dusart_mesh_upper_group397_part06
import Definitions.hex_67.hex_3a.Def_dusart_mesh_upper_group397_part07
import Definitions.hex_f2.hex_cc.Def_dusart_mesh_upper_group397_part08
import Definitions.hex_0b.hex_cb.Def_dusart_mesh_upper_group397_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g397 : DusartNumeric.GenericSpec 5049278720 5066055936 5049204621078255 5065976792211071 := by
 intro S step compose
 exact (compose (g397_part0 S step @compose) (compose (g397_part1 S step @compose) (compose (g397_part2 S step @compose) (compose (g397_part3 S step @compose) (compose (g397_part4 S step @compose) (compose (g397_part5 S step @compose) (compose (g397_part6 S step @compose) (compose (g397_part7 S step @compose) (compose (g397_part8 S step @compose) (g397_part9 S step @compose))))))))))
end DusartFinitePlain


