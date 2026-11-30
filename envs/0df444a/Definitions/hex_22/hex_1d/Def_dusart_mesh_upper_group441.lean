-- Prove2me | Definitions.hex_22.hex_1d.Def_dusart_mesh_upper_group441
-- name    : dusart_mesh_upper_group441
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:15.569924+00:00
-- url     : https://prove2.me/theorems/221dbad4-fe00-435c-bc7a-201a4783acb4
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1f.hex_d5.Def_dusart_mesh_upper_group441_part00
import Definitions.hex_b8.hex_ab.Def_dusart_mesh_upper_group441_part01
import Definitions.hex_9d.hex_c7.Def_dusart_mesh_upper_group441_part02
import Definitions.hex_8b.hex_c5.Def_dusart_mesh_upper_group441_part03
import Definitions.hex_83.hex_fc.Def_dusart_mesh_upper_group441_part04
import Definitions.hex_9e.hex_06.Def_dusart_mesh_upper_group441_part05
import Definitions.hex_41.hex_30.Def_dusart_mesh_upper_group441_part06
import Definitions.hex_a6.hex_b6.Def_dusart_mesh_upper_group441_part07
import Definitions.hex_7d.hex_a8.Def_dusart_mesh_upper_group441_part08
import Definitions.hex_56.hex_07.Def_dusart_mesh_upper_group441_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g441 : DusartNumeric.GenericSpec 5787476224 5804253440 5787412052161762 5804192811476465 := by
 intro S step compose
 exact (compose (g441_part0 S step @compose) (compose (g441_part1 S step @compose) (compose (g441_part2 S step @compose) (compose (g441_part3 S step @compose) (compose (g441_part4 S step @compose) (compose (g441_part5 S step @compose) (compose (g441_part6 S step @compose) (compose (g441_part7 S step @compose) (compose (g441_part8 S step @compose) (g441_part9 S step @compose))))))))))
end DusartFinitePlain


