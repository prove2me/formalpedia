-- Prove2me | Definitions.hex_da.hex_56.Def_dusart_mesh_upper_group665
-- name    : dusart_mesh_upper_group665
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:13:13.658978+00:00
-- url     : https://prove2.me/theorems/da563f5c-83bb-49b4-9035-4ed20d4fd207
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_98.hex_56.Def_dusart_mesh_upper_group665_part00
import Definitions.hex_1f.hex_18.Def_dusart_mesh_upper_group665_part01
import Definitions.hex_ec.hex_95.Def_dusart_mesh_upper_group665_part02
import Definitions.hex_d4.hex_94.Def_dusart_mesh_upper_group665_part03
import Definitions.hex_12.hex_a1.Def_dusart_mesh_upper_group665_part04
import Definitions.hex_03.hex_ca.Def_dusart_mesh_upper_group665_part05
import Definitions.hex_0f.hex_5f.Def_dusart_mesh_upper_group665_part06
import Definitions.hex_f7.hex_07.Def_dusart_mesh_upper_group665_part07
import Definitions.hex_a5.hex_81.Def_dusart_mesh_upper_group665_part08
import Definitions.hex_fe.hex_ce.Def_dusart_mesh_upper_group665_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g665 : DusartNumeric.GenericSpec 9545572608 9562349824 9545474271302836 9562248899246487 := by
 intro S step compose
 exact (compose (g665_part0 S step @compose) (compose (g665_part1 S step @compose) (compose (g665_part2 S step @compose) (compose (g665_part3 S step @compose) (compose (g665_part4 S step @compose) (compose (g665_part5 S step @compose) (compose (g665_part6 S step @compose) (compose (g665_part7 S step @compose) (compose (g665_part8 S step @compose) (g665_part9 S step @compose))))))))))
end DusartFinitePlain


