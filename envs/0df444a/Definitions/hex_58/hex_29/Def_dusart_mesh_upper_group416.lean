-- Prove2me | Definitions.hex_58.hex_29.Def_dusart_mesh_upper_group416
-- name    : dusart_mesh_upper_group416
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:42:16.19628+00:00
-- url     : https://prove2.me/theorems/5829db46-9b92-4286-aeef-857655eeea4d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_91.hex_08.Def_dusart_mesh_upper_group416_part00
import Definitions.hex_c7.hex_b0.Def_dusart_mesh_upper_group416_part01
import Definitions.hex_e5.hex_78.Def_dusart_mesh_upper_group416_part02
import Definitions.hex_b6.hex_ed.Def_dusart_mesh_upper_group416_part03
import Definitions.hex_d8.hex_e3.Def_dusart_mesh_upper_group416_part04
import Definitions.hex_4e.hex_00.Def_dusart_mesh_upper_group416_part05
import Definitions.hex_58.hex_c1.Def_dusart_mesh_upper_group416_part06
import Definitions.hex_1e.hex_22.Def_dusart_mesh_upper_group416_part07
import Definitions.hex_54.hex_b7.Def_dusart_mesh_upper_group416_part08
import Definitions.hex_96.hex_a4.Def_dusart_mesh_upper_group416_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g416 : DusartNumeric.GenericSpec 5368045824 5384823040 5367972142094645 5384753289893376 := by
 intro S step compose
 exact (compose (g416_part0 S step @compose) (compose (g416_part1 S step @compose) (compose (g416_part2 S step @compose) (compose (g416_part3 S step @compose) (compose (g416_part4 S step @compose) (compose (g416_part5 S step @compose) (compose (g416_part6 S step @compose) (compose (g416_part7 S step @compose) (compose (g416_part8 S step @compose) (g416_part9 S step @compose))))))))))
end DusartFinitePlain


