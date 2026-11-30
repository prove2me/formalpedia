-- Prove2me | Definitions.hex_58.hex_70.Def_dusart_mesh_upper_group454
-- name    : dusart_mesh_upper_group454
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:49:01.537141+00:00
-- url     : https://prove2.me/theorems/5870d45d-3420-42c8-bf5a-261d4302f8fa
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_11.hex_22.Def_dusart_mesh_upper_group454_part00
import Definitions.hex_a4.hex_cc.Def_dusart_mesh_upper_group454_part01
import Definitions.hex_d1.hex_57.Def_dusart_mesh_upper_group454_part02
import Definitions.hex_b1.hex_84.Def_dusart_mesh_upper_group454_part03
import Definitions.hex_59.hex_a0.Def_dusart_mesh_upper_group454_part04
import Definitions.hex_df.hex_4f.Def_dusart_mesh_upper_group454_part05
import Definitions.hex_bb.hex_d5.Def_dusart_mesh_upper_group454_part06
import Definitions.hex_70.hex_76.Def_dusart_mesh_upper_group454_part07
import Definitions.hex_cb.hex_9f.Def_dusart_mesh_upper_group454_part08
import Definitions.hex_d9.hex_de.Def_dusart_mesh_upper_group454_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g454 : DusartNumeric.GenericSpec 6005580032 6022357248 6005513544703345 6022288800016644 := by
 intro S step compose
 exact (compose (g454_part0 S step @compose) (compose (g454_part1 S step @compose) (compose (g454_part2 S step @compose) (compose (g454_part3 S step @compose) (compose (g454_part4 S step @compose) (compose (g454_part5 S step @compose) (compose (g454_part6 S step @compose) (compose (g454_part7 S step @compose) (compose (g454_part8 S step @compose) (g454_part9 S step @compose))))))))))
end DusartFinitePlain


