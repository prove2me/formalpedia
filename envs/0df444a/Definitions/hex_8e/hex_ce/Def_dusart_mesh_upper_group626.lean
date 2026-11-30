-- Prove2me | Definitions.hex_8e.hex_ce.Def_dusart_mesh_upper_group626
-- name    : dusart_mesh_upper_group626
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:27.574493+00:00
-- url     : https://prove2.me/theorems/8ece9d8f-c326-4ec4-874b-d742343a3227
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c2.hex_10.Def_dusart_mesh_upper_group626_part00
import Definitions.hex_d8.hex_ba.Def_dusart_mesh_upper_group626_part01
import Definitions.hex_9c.hex_19.Def_dusart_mesh_upper_group626_part02
import Definitions.hex_cd.hex_69.Def_dusart_mesh_upper_group626_part03
import Definitions.hex_ce.hex_ac.Def_dusart_mesh_upper_group626_part04
import Definitions.hex_72.hex_c7.Def_dusart_mesh_upper_group626_part05
import Definitions.hex_e5.hex_d4.Def_dusart_mesh_upper_group626_part06
import Definitions.hex_80.hex_b0.Def_dusart_mesh_upper_group626_part07
import Definitions.hex_00.hex_d1.Def_dusart_mesh_upper_group626_part08
import Definitions.hex_25.hex_4c.Def_dusart_mesh_upper_group626_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g626 : DusartNumeric.GenericSpec 8891261184 8908038400 8891174447209440 8907943290773587 := by
 intro S step compose
 exact (compose (g626_part0 S step @compose) (compose (g626_part1 S step @compose) (compose (g626_part2 S step @compose) (compose (g626_part3 S step @compose) (compose (g626_part4 S step @compose) (compose (g626_part5 S step @compose) (compose (g626_part6 S step @compose) (compose (g626_part7 S step @compose) (compose (g626_part8 S step @compose) (g626_part9 S step @compose))))))))))
end DusartFinitePlain


