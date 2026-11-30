-- Prove2me | Definitions.hex_9b.hex_5d.Def_dusart_mesh_upper_group500
-- name    : dusart_mesh_upper_group500
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:53:25.976892+00:00
-- url     : https://prove2.me/theorems/9b5d072f-6806-4f8a-a98a-2f00f91d9489
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3e.hex_9b.Def_dusart_mesh_upper_group500_part00
import Definitions.hex_f3.hex_29.Def_dusart_mesh_upper_group500_part01
import Definitions.hex_47.hex_8c.Def_dusart_mesh_upper_group500_part02
import Definitions.hex_20.hex_8e.Def_dusart_mesh_upper_group500_part03
import Definitions.hex_6d.hex_8e.Def_dusart_mesh_upper_group500_part04
import Definitions.hex_d7.hex_58.Def_dusart_mesh_upper_group500_part05
import Definitions.hex_9f.hex_e7.Def_dusart_mesh_upper_group500_part06
import Definitions.hex_06.hex_7b.Def_dusart_mesh_upper_group500_part07
import Definitions.hex_22.hex_aa.Def_dusart_mesh_upper_group500_part08
import Definitions.hex_11.hex_e6.Def_dusart_mesh_upper_group500_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g500 : DusartNumeric.GenericSpec 6777331968 6794109184 6777276656397123 6794064458272428 := by
 intro S step compose
 exact (compose (g500_part0 S step @compose) (compose (g500_part1 S step @compose) (compose (g500_part2 S step @compose) (compose (g500_part3 S step @compose) (compose (g500_part4 S step @compose) (compose (g500_part5 S step @compose) (compose (g500_part6 S step @compose) (compose (g500_part7 S step @compose) (compose (g500_part8 S step @compose) (g500_part9 S step @compose))))))))))
end DusartFinitePlain


