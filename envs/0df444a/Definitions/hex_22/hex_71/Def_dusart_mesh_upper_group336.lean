-- Prove2me | Definitions.hex_22.hex_71.Def_dusart_mesh_upper_group336
-- name    : dusart_mesh_upper_group336
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:29:49.387979+00:00
-- url     : https://prove2.me/theorems/2271ca4a-b1d3-4dd1-9ad2-7d1797e4ed32
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_35.hex_c5.Def_dusart_mesh_upper_group336_part00
import Definitions.hex_53.hex_d8.Def_dusart_mesh_upper_group336_part01
import Definitions.hex_3c.hex_a4.Def_dusart_mesh_upper_group336_part02
import Definitions.hex_88.hex_8a.Def_dusart_mesh_upper_group336_part03
import Definitions.hex_5a.hex_f8.Def_dusart_mesh_upper_group336_part04
import Definitions.hex_3c.hex_56.Def_dusart_mesh_upper_group336_part05
import Definitions.hex_72.hex_5a.Def_dusart_mesh_upper_group336_part06
import Definitions.hex_5a.hex_77.Def_dusart_mesh_upper_group336_part07
import Definitions.hex_a8.hex_eb.Def_dusart_mesh_upper_group336_part08
import Definitions.hex_0b.hex_90.Def_dusart_mesh_upper_group336_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g336 : DusartNumeric.GenericSpec 4025868544 4042645760 4025812541910781 4042586689850676 := by
 intro S step compose
 exact (compose (g336_part0 S step @compose) (compose (g336_part1 S step @compose) (compose (g336_part2 S step @compose) (compose (g336_part3 S step @compose) (compose (g336_part4 S step @compose) (compose (g336_part5 S step @compose) (compose (g336_part6 S step @compose) (compose (g336_part7 S step @compose) (compose (g336_part8 S step @compose) (g336_part9 S step @compose))))))))))
end DusartFinitePlain


