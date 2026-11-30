-- Prove2me | Definitions.hex_5f.hex_38.Def_dusart_mesh_upper_group211
-- name    : dusart_mesh_upper_group211
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:33.734176+00:00
-- url     : https://prove2.me/theorems/5f3883d8-00c2-4a99-a6a5-eb2f638ae17e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e1.hex_a9.Def_dusart_mesh_upper_group211_part00
import Definitions.hex_5e.hex_4d.Def_dusart_mesh_upper_group211_part01
import Definitions.hex_aa.hex_b7.Def_dusart_mesh_upper_group211_part02
import Definitions.hex_da.hex_e9.Def_dusart_mesh_upper_group211_part03
import Definitions.hex_61.hex_c4.Def_dusart_mesh_upper_group211_part04
import Definitions.hex_13.hex_87.Def_dusart_mesh_upper_group211_part05
import Definitions.hex_04.hex_5f.Def_dusart_mesh_upper_group211_part06
import Definitions.hex_91.hex_59.Def_dusart_mesh_upper_group211_part07
import Definitions.hex_00.hex_5c.Def_dusart_mesh_upper_group211_part08
import Definitions.hex_1b.hex_80.Def_dusart_mesh_upper_group211_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g211 : DusartNumeric.GenericSpec 1928716544 1945493760 1928660084942988 1945437962943639 := by
 intro S step compose
 exact (compose (g211_part0 S step @compose) (compose (g211_part1 S step @compose) (compose (g211_part2 S step @compose) (compose (g211_part3 S step @compose) (compose (g211_part4 S step @compose) (compose (g211_part5 S step @compose) (compose (g211_part6 S step @compose) (compose (g211_part7 S step @compose) (compose (g211_part8 S step @compose) (g211_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g211


