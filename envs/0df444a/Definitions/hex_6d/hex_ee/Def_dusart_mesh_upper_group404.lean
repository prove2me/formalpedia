-- Prove2me | Definitions.hex_6d.hex_ee.Def_dusart_mesh_upper_group404
-- name    : dusart_mesh_upper_group404
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:42:12.578742+00:00
-- url     : https://prove2.me/theorems/6dee0483-e145-4c09-ad70-970ec26cefab
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_81.hex_54.Def_dusart_mesh_upper_group404_part00
import Definitions.hex_bb.hex_e8.Def_dusart_mesh_upper_group404_part01
import Definitions.hex_4e.hex_b4.Def_dusart_mesh_upper_group404_part02
import Definitions.hex_fe.hex_a4.Def_dusart_mesh_upper_group404_part03
import Definitions.hex_bd.hex_27.Def_dusart_mesh_upper_group404_part04
import Definitions.hex_83.hex_0e.Def_dusart_mesh_upper_group404_part05
import Definitions.hex_1b.hex_67.Def_dusart_mesh_upper_group404_part06
import Definitions.hex_cc.hex_60.Def_dusart_mesh_upper_group404_part07
import Definitions.hex_61.hex_a8.Def_dusart_mesh_upper_group404_part08
import Definitions.hex_11.hex_14.Def_dusart_mesh_upper_group404_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g404 : DusartNumeric.GenericSpec 5166719232 5183496448 5166641741270139 5183416133688568 := by
 intro S step compose
 exact (compose (g404_part0 S step @compose) (compose (g404_part1 S step @compose) (compose (g404_part2 S step @compose) (compose (g404_part3 S step @compose) (compose (g404_part4 S step @compose) (compose (g404_part5 S step @compose) (compose (g404_part6 S step @compose) (compose (g404_part7 S step @compose) (compose (g404_part8 S step @compose) (g404_part9 S step @compose))))))))))
end DusartFinitePlain


