-- Prove2me | Definitions.hex_b3.hex_4a.Def_dusart_mesh_upper_group480
-- name    : dusart_mesh_upper_group480
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:43.841335+00:00
-- url     : https://prove2.me/theorems/b34a19e9-f417-481c-8530-25bb1e90cc99
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_68.hex_33.Def_dusart_mesh_upper_group480_part00
import Definitions.hex_ce.hex_ff.Def_dusart_mesh_upper_group480_part01
import Definitions.hex_cf.hex_34.Def_dusart_mesh_upper_group480_part02
import Definitions.hex_c5.hex_12.Def_dusart_mesh_upper_group480_part03
import Definitions.hex_f9.hex_a2.Def_dusart_mesh_upper_group480_part04
import Definitions.hex_81.hex_31.Def_dusart_mesh_upper_group480_part05
import Definitions.hex_da.hex_11.Def_dusart_mesh_upper_group480_part06
import Definitions.hex_b6.hex_15.Def_dusart_mesh_upper_group480_part07
import Definitions.hex_44.hex_8c.Def_dusart_mesh_upper_group480_part08
import Definitions.hex_a8.hex_39.Def_dusart_mesh_upper_group480_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g480 : DusartNumeric.GenericSpec 6441787648 6458564864 6441698088936622 6458465810877130 := by
 intro S step compose
 exact (compose (g480_part0 S step @compose) (compose (g480_part1 S step @compose) (compose (g480_part2 S step @compose) (compose (g480_part3 S step @compose) (compose (g480_part4 S step @compose) (compose (g480_part5 S step @compose) (compose (g480_part6 S step @compose) (compose (g480_part7 S step @compose) (compose (g480_part8 S step @compose) (g480_part9 S step @compose))))))))))
end DusartFinitePlain


