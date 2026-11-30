-- Prove2me | Definitions.hex_30.hex_76.Def_dusart_mesh_upper_group173
-- name    : dusart_mesh_upper_group173
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:58:29.677988+00:00
-- url     : https://prove2.me/theorems/30761f13-1ba2-4d02-85b0-ca56e79a10aa
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2f.hex_93.Def_dusart_mesh_upper_group173_part00
import Definitions.hex_b7.hex_4b.Def_dusart_mesh_upper_group173_part01
import Definitions.hex_8f.hex_0a.Def_dusart_mesh_upper_group173_part02
import Definitions.hex_dd.hex_bd.Def_dusart_mesh_upper_group173_part03
import Definitions.hex_0d.hex_d0.Def_dusart_mesh_upper_group173_part04
import Definitions.hex_99.hex_07.Def_dusart_mesh_upper_group173_part05
import Definitions.hex_eb.hex_db.Def_dusart_mesh_upper_group173_part06
import Definitions.hex_33.hex_d6.Def_dusart_mesh_upper_group173_part07
import Definitions.hex_af.hex_27.Def_dusart_mesh_upper_group173_part08
import Definitions.hex_b7.hex_9f.Def_dusart_mesh_upper_group173_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g173 : DusartNumeric.GenericSpec 1291182336 1307959552 1291149351573464 1307919231119769 := by
 intro S step compose
 exact (compose (g173_part0 S step @compose) (compose (g173_part1 S step @compose) (compose (g173_part2 S step @compose) (compose (g173_part3 S step @compose) (compose (g173_part4 S step @compose) (compose (g173_part5 S step @compose) (compose (g173_part6 S step @compose) (compose (g173_part7 S step @compose) (compose (g173_part8 S step @compose) (g173_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g173


