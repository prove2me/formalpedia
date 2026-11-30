-- Prove2me | Definitions.hex_b1.hex_64.Def_dusart_mesh_upper_group348
-- name    : dusart_mesh_upper_group348
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:33:03.212201+00:00
-- url     : https://prove2.me/theorems/b164b509-0dfc-490c-abc4-5e1cb5cc8ef7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_53.hex_03.Def_dusart_mesh_upper_group348_part00
import Definitions.hex_9e.hex_bb.Def_dusart_mesh_upper_group348_part01
import Definitions.hex_b7.hex_41.Def_dusart_mesh_upper_group348_part02
import Definitions.hex_14.hex_1c.Def_dusart_mesh_upper_group348_part03
import Definitions.hex_12.hex_ab.Def_dusart_mesh_upper_group348_part04
import Definitions.hex_ea.hex_b9.Def_dusart_mesh_upper_group348_part05
import Definitions.hex_63.hex_1d.Def_dusart_mesh_upper_group348_part06
import Definitions.hex_84.hex_4d.Def_dusart_mesh_upper_group348_part07
import Definitions.hex_8d.hex_31.Def_dusart_mesh_upper_group348_part08
import Definitions.hex_74.hex_45.Def_dusart_mesh_upper_group348_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g348 : DusartNumeric.GenericSpec 4227195136 4243972352 4227121894215434 4243898703380725 := by
 intro S step compose
 exact (compose (g348_part0 S step @compose) (compose (g348_part1 S step @compose) (compose (g348_part2 S step @compose) (compose (g348_part3 S step @compose) (compose (g348_part4 S step @compose) (compose (g348_part5 S step @compose) (compose (g348_part6 S step @compose) (compose (g348_part7 S step @compose) (compose (g348_part8 S step @compose) (g348_part9 S step @compose))))))))))
end DusartFinitePlain


