-- Prove2me | Definitions.hex_1e.hex_9e.Def_dusart_mesh_upper_group156
-- name    : dusart_mesh_upper_group156
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:58:20.526986+00:00
-- url     : https://prove2.me/theorems/1e9e3cea-a485-4152-a254-66358b5bcb57
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_33.hex_64.Def_dusart_mesh_upper_group156_part00
import Definitions.hex_c1.hex_99.Def_dusart_mesh_upper_group156_part01
import Definitions.hex_27.hex_1f.Def_dusart_mesh_upper_group156_part02
import Definitions.hex_a1.hex_ec.Def_dusart_mesh_upper_group156_part03
import Definitions.hex_55.hex_54.Def_dusart_mesh_upper_group156_part04
import Definitions.hex_17.hex_05.Def_dusart_mesh_upper_group156_part05
import Definitions.hex_81.hex_34.Def_dusart_mesh_upper_group156_part06
import Definitions.hex_ec.hex_30.Def_dusart_mesh_upper_group156_part07
import Definitions.hex_77.hex_80.Def_dusart_mesh_upper_group156_part08
import Definitions.hex_a0.hex_09.Def_dusart_mesh_upper_group156_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g156 : DusartNumeric.GenericSpec 1005969664 1022746880 1005945207631586 1022722507234257 := by
 intro S step compose
 exact (compose (g156_part0 S step @compose) (compose (g156_part1 S step @compose) (compose (g156_part2 S step @compose) (compose (g156_part3 S step @compose) (compose (g156_part4 S step @compose) (compose (g156_part5 S step @compose) (compose (g156_part6 S step @compose) (compose (g156_part7 S step @compose) (compose (g156_part8 S step @compose) (g156_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g156


