-- Prove2me | Definitions.hex_91.hex_7a.Def_dusart_mesh_upper_group675
-- name    : dusart_mesh_upper_group675
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:15:58.202002+00:00
-- url     : https://prove2.me/theorems/917aeb7f-e210-466a-9720-1c9711b97bcc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e0.hex_45.Def_dusart_mesh_upper_group675_part00
import Definitions.hex_1b.hex_41.Def_dusart_mesh_upper_group675_part01
import Definitions.hex_64.hex_e9.Def_dusart_mesh_upper_group675_part02
import Definitions.hex_58.hex_76.Def_dusart_mesh_upper_group675_part03
import Definitions.hex_db.hex_68.Def_dusart_mesh_upper_group675_part04
import Definitions.hex_77.hex_ce.Def_dusart_mesh_upper_group675_part05
import Definitions.hex_5f.hex_53.Def_dusart_mesh_upper_group675_part06
import Definitions.hex_ec.hex_03.Def_dusart_mesh_upper_group675_part07
import Definitions.hex_22.hex_d5.Def_dusart_mesh_upper_group675_part08
import Definitions.hex_e5.hex_32.Def_dusart_mesh_upper_group675_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g675 : DusartNumeric.GenericSpec 9713344768 9730121984 9713303867841264 9730071355745047 := by
 intro S step compose
 exact (compose (g675_part0 S step @compose) (compose (g675_part1 S step @compose) (compose (g675_part2 S step @compose) (compose (g675_part3 S step @compose) (compose (g675_part4 S step @compose) (compose (g675_part5 S step @compose) (compose (g675_part6 S step @compose) (compose (g675_part7 S step @compose) (compose (g675_part8 S step @compose) (g675_part9 S step @compose))))))))))
end DusartFinitePlain


