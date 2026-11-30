-- Prove2me | Definitions.hex_0c.hex_b3.Def_dusart_mesh_upper_group648
-- name    : dusart_mesh_upper_group648
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:11:42.645991+00:00
-- url     : https://prove2.me/theorems/0cb3056d-444e-40db-831a-1dce99474ad2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a8.hex_f6.Def_dusart_mesh_upper_group648_part00
import Definitions.hex_55.hex_54.Def_dusart_mesh_upper_group648_part01
import Definitions.hex_25.hex_8f.Def_dusart_mesh_upper_group648_part02
import Definitions.hex_b6.hex_ce.Def_dusart_mesh_upper_group648_part03
import Definitions.hex_48.hex_d6.Def_dusart_mesh_upper_group648_part04
import Definitions.hex_43.hex_cd.Def_dusart_mesh_upper_group648_part05
import Definitions.hex_6d.hex_70.Def_dusart_mesh_upper_group648_part06
import Definitions.hex_61.hex_e6.Def_dusart_mesh_upper_group648_part07
import Definitions.hex_e3.hex_9c.Def_dusart_mesh_upper_group648_part08
import Definitions.hex_3f.hex_66.Def_dusart_mesh_upper_group648_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g648 : DusartNumeric.GenericSpec 9260359936 9277137152 9260257114797993 9277051456582685 := by
 intro S step compose
 exact (compose (g648_part0 S step @compose) (compose (g648_part1 S step @compose) (compose (g648_part2 S step @compose) (compose (g648_part3 S step @compose) (compose (g648_part4 S step @compose) (compose (g648_part5 S step @compose) (compose (g648_part6 S step @compose) (compose (g648_part7 S step @compose) (compose (g648_part8 S step @compose) (g648_part9 S step @compose))))))))))
end DusartFinitePlain


