-- Prove2me | Definitions.hex_4d.hex_7c.Def_dusart_mesh_upper_group154
-- name    : dusart_mesh_upper_group154
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:06.009316+00:00
-- url     : https://prove2.me/theorems/4d7c4296-04ad-4ec6-af3e-19dd7eb46018
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_68.hex_e4.Def_dusart_mesh_upper_group154_part00
import Definitions.hex_a4.hex_f1.Def_dusart_mesh_upper_group154_part01
import Definitions.hex_a8.hex_c8.Def_dusart_mesh_upper_group154_part02
import Definitions.hex_42.hex_46.Def_dusart_mesh_upper_group154_part03
import Definitions.hex_60.hex_41.Def_dusart_mesh_upper_group154_part04
import Definitions.hex_47.hex_ee.Def_dusart_mesh_upper_group154_part05
import Definitions.hex_4c.hex_d4.Def_dusart_mesh_upper_group154_part06
import Definitions.hex_82.hex_b3.Def_dusart_mesh_upper_group154_part07
import Definitions.hex_9e.hex_ce.Def_dusart_mesh_upper_group154_part08
import Definitions.hex_67.hex_4d.Def_dusart_mesh_upper_group154_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g154 : DusartNumeric.GenericSpec 972415232 989192448 972387840501709 989162585972800 := by
 intro S step compose
 exact (compose (g154_part0 S step @compose) (compose (g154_part1 S step @compose) (compose (g154_part2 S step @compose) (compose (g154_part3 S step @compose) (compose (g154_part4 S step @compose) (compose (g154_part5 S step @compose) (compose (g154_part6 S step @compose) (compose (g154_part7 S step @compose) (compose (g154_part8 S step @compose) (g154_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g154


