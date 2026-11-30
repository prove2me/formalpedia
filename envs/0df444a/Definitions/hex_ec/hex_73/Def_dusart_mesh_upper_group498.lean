-- Prove2me | Definitions.hex_ec.hex_73.Def_dusart_mesh_upper_group498
-- name    : dusart_mesh_upper_group498
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:51:44.222012+00:00
-- url     : https://prove2.me/theorems/ec738cb8-00f6-4ef8-803e-68feaf2985aa
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_de.hex_5d.Def_dusart_mesh_upper_group498_part00
import Definitions.hex_40.hex_97.Def_dusart_mesh_upper_group498_part01
import Definitions.hex_27.hex_c3.Def_dusart_mesh_upper_group498_part02
import Definitions.hex_04.hex_7b.Def_dusart_mesh_upper_group498_part03
import Definitions.hex_99.hex_a0.Def_dusart_mesh_upper_group498_part04
import Definitions.hex_a3.hex_95.Def_dusart_mesh_upper_group498_part05
import Definitions.hex_a6.hex_31.Def_dusart_mesh_upper_group498_part06
import Definitions.hex_9c.hex_99.Def_dusart_mesh_upper_group498_part07
import Definitions.hex_75.hex_82.Def_dusart_mesh_upper_group498_part08
import Definitions.hex_c4.hex_3c.Def_dusart_mesh_upper_group498_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g498 : DusartNumeric.GenericSpec 6743777536 6760554752 6743706746028718 6760498657715917 := by
 intro S step compose
 exact (compose (g498_part0 S step @compose) (compose (g498_part1 S step @compose) (compose (g498_part2 S step @compose) (compose (g498_part3 S step @compose) (compose (g498_part4 S step @compose) (compose (g498_part5 S step @compose) (compose (g498_part6 S step @compose) (compose (g498_part7 S step @compose) (compose (g498_part8 S step @compose) (g498_part9 S step @compose))))))))))
end DusartFinitePlain


