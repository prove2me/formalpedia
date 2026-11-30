-- Prove2me | Definitions.hex_0b.hex_2a.Def_dusart_mesh_upper_group315
-- name    : dusart_mesh_upper_group315
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:22:48.601903+00:00
-- url     : https://prove2.me/theorems/0b2aee75-758f-4619-aaec-28bb29fc3243
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ba.hex_6c.Def_dusart_mesh_upper_group315_part00
import Definitions.hex_90.hex_ab.Def_dusart_mesh_upper_group315_part01
import Definitions.hex_26.hex_79.Def_dusart_mesh_upper_group315_part02
import Definitions.hex_fe.hex_9b.Def_dusart_mesh_upper_group315_part03
import Definitions.hex_34.hex_a7.Def_dusart_mesh_upper_group315_part04
import Definitions.hex_f9.hex_ba.Def_dusart_mesh_upper_group315_part05
import Definitions.hex_31.hex_15.Def_dusart_mesh_upper_group315_part06
import Definitions.hex_db.hex_9e.Def_dusart_mesh_upper_group315_part07
import Definitions.hex_db.hex_4d.Def_dusart_mesh_upper_group315_part08
import Definitions.hex_69.hex_68.Def_dusart_mesh_upper_group315_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g315 : DusartNumeric.GenericSpec 3673547008 3690324224 3673509455822833 3690281260112066 := by
 intro S step compose
 exact (compose (g315_part0 S step @compose) (compose (g315_part1 S step @compose) (compose (g315_part2 S step @compose) (compose (g315_part3 S step @compose) (compose (g315_part4 S step @compose) (compose (g315_part5 S step @compose) (compose (g315_part6 S step @compose) (compose (g315_part7 S step @compose) (compose (g315_part8 S step @compose) (g315_part9 S step @compose))))))))))
end DusartFinitePlain


