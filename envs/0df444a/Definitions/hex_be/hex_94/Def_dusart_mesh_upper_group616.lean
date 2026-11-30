-- Prove2me | Definitions.hex_be.hex_94.Def_dusart_mesh_upper_group616
-- name    : dusart_mesh_upper_group616
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:56.499918+00:00
-- url     : https://prove2.me/theorems/be94052a-675c-48c6-8950-e207e6e657cb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1d.hex_04.Def_dusart_mesh_upper_group616_part00
import Definitions.hex_f4.hex_e1.Def_dusart_mesh_upper_group616_part01
import Definitions.hex_b7.hex_58.Def_dusart_mesh_upper_group616_part02
import Definitions.hex_68.hex_db.Def_dusart_mesh_upper_group616_part03
import Definitions.hex_b9.hex_81.Def_dusart_mesh_upper_group616_part04
import Definitions.hex_a1.hex_e2.Def_dusart_mesh_upper_group616_part05
import Definitions.hex_14.hex_10.Def_dusart_mesh_upper_group616_part06
import Definitions.hex_2b.hex_ba.Def_dusart_mesh_upper_group616_part07
import Definitions.hex_92.hex_80.Def_dusart_mesh_upper_group616_part08
import Definitions.hex_89.hex_6c.Def_dusart_mesh_upper_group616_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g616 : DusartNumeric.GenericSpec 8723489024 8740266240 8723415837193694 8740193251972121 := by
 intro S step compose
 exact (compose (g616_part0 S step @compose) (compose (g616_part1 S step @compose) (compose (g616_part2 S step @compose) (compose (g616_part3 S step @compose) (compose (g616_part4 S step @compose) (compose (g616_part5 S step @compose) (compose (g616_part6 S step @compose) (compose (g616_part7 S step @compose) (compose (g616_part8 S step @compose) (g616_part9 S step @compose))))))))))
end DusartFinitePlain


