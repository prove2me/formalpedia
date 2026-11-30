-- Prove2me | Definitions.hex_6c.hex_a2.Def_dusart_mesh_upper_group268
-- name    : dusart_mesh_upper_group268
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:05:42.777244+00:00
-- url     : https://prove2.me/theorems/6ca257c7-b90e-4817-bcc8-6212cea1a385
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_00.hex_af.Def_dusart_mesh_upper_group268_part00
import Definitions.hex_2f.hex_6a.Def_dusart_mesh_upper_group268_part01
import Definitions.hex_90.hex_c7.Def_dusart_mesh_upper_group268_part02
import Definitions.hex_c8.hex_b1.Def_dusart_mesh_upper_group268_part03
import Definitions.hex_1a.hex_8b.Def_dusart_mesh_upper_group268_part04
import Definitions.hex_a7.hex_ba.Def_dusart_mesh_upper_group268_part05
import Definitions.hex_8b.hex_5d.Def_dusart_mesh_upper_group268_part06
import Definitions.hex_22.hex_5a.Def_dusart_mesh_upper_group268_part07
import Definitions.hex_2a.hex_55.Def_dusart_mesh_upper_group268_part08
import Definitions.hex_db.hex_b1.Def_dusart_mesh_upper_group268_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g268 : DusartNumeric.GenericSpec 2885017856 2901795072 2884978471758475 2901755195963561 := by
 intro S step compose
 exact (compose (g268_part0 S step @compose) (compose (g268_part1 S step @compose) (compose (g268_part2 S step @compose) (compose (g268_part3 S step @compose) (compose (g268_part4 S step @compose) (compose (g268_part5 S step @compose) (compose (g268_part6 S step @compose) (compose (g268_part7 S step @compose) (compose (g268_part8 S step @compose) (g268_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g268


