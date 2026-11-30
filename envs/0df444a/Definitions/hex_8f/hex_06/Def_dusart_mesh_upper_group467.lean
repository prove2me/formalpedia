-- Prove2me | Definitions.hex_8f.hex_06.Def_dusart_mesh_upper_group467
-- name    : dusart_mesh_upper_group467
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:49:01.157074+00:00
-- url     : https://prove2.me/theorems/8f061ace-bfce-45f1-87c2-c0bcc63f9394
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f4.hex_cb.Def_dusart_mesh_upper_group467_part00
import Definitions.hex_9b.hex_ea.Def_dusart_mesh_upper_group467_part01
import Definitions.hex_a3.hex_7b.Def_dusart_mesh_upper_group467_part02
import Definitions.hex_78.hex_e8.Def_dusart_mesh_upper_group467_part03
import Definitions.hex_7a.hex_e4.Def_dusart_mesh_upper_group467_part04
import Definitions.hex_1f.hex_9d.Def_dusart_mesh_upper_group467_part05
import Definitions.hex_df.hex_76.Def_dusart_mesh_upper_group467_part06
import Definitions.hex_99.hex_87.Def_dusart_mesh_upper_group467_part07
import Definitions.hex_73.hex_52.Def_dusart_mesh_upper_group467_part08
import Definitions.hex_18.hex_3b.Def_dusart_mesh_upper_group467_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g467 : DusartNumeric.GenericSpec 6223683840 6240461056 6223635651701983 6240415750874133 := by
 intro S step compose
 exact (compose (g467_part0 S step @compose) (compose (g467_part1 S step @compose) (compose (g467_part2 S step @compose) (compose (g467_part3 S step @compose) (compose (g467_part4 S step @compose) (compose (g467_part5 S step @compose) (compose (g467_part6 S step @compose) (compose (g467_part7 S step @compose) (compose (g467_part8 S step @compose) (g467_part9 S step @compose))))))))))
end DusartFinitePlain


