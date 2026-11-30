-- Prove2me | Definitions.hex_95.hex_39.Def_dusart_mesh_upper_group352
-- name    : dusart_mesh_upper_group352
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:33:15.526807+00:00
-- url     : https://prove2.me/theorems/9539f15b-4253-4dc1-9861-1dd331ffb27f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ca.hex_27.Def_dusart_mesh_upper_group352_part00
import Definitions.hex_7a.hex_0d.Def_dusart_mesh_upper_group352_part01
import Definitions.hex_d1.hex_da.Def_dusart_mesh_upper_group352_part02
import Definitions.hex_13.hex_ee.Def_dusart_mesh_upper_group352_part03
import Definitions.hex_ee.hex_da.Def_dusart_mesh_upper_group352_part04
import Definitions.hex_87.hex_eb.Def_dusart_mesh_upper_group352_part05
import Definitions.hex_34.hex_78.Def_dusart_mesh_upper_group352_part06
import Definitions.hex_f9.hex_b1.Def_dusart_mesh_upper_group352_part07
import Definitions.hex_68.hex_00.Def_dusart_mesh_upper_group352_part08
import Definitions.hex_2b.hex_1b.Def_dusart_mesh_upper_group352_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g352 : DusartNumeric.GenericSpec 4294304000 4311081216 4294236237232646 4311003407231951 := by
 intro S step compose
 exact (compose (g352_part0 S step @compose) (compose (g352_part1 S step @compose) (compose (g352_part2 S step @compose) (compose (g352_part3 S step @compose) (compose (g352_part4 S step @compose) (compose (g352_part5 S step @compose) (compose (g352_part6 S step @compose) (compose (g352_part7 S step @compose) (compose (g352_part8 S step @compose) (g352_part9 S step @compose))))))))))
end DusartFinitePlain


