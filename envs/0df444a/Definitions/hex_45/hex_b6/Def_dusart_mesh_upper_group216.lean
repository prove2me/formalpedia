-- Prove2me | Definitions.hex_45.hex_b6.Def_dusart_mesh_upper_group216
-- name    : dusart_mesh_upper_group216
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:05.592166+00:00
-- url     : https://prove2.me/theorems/45b6f19f-69d4-4923-90a1-a71bb01f55fc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_bf.hex_35.Def_dusart_mesh_upper_group216_part00
import Definitions.hex_65.hex_1c.Def_dusart_mesh_upper_group216_part01
import Definitions.hex_f1.hex_71.Def_dusart_mesh_upper_group216_part02
import Definitions.hex_1e.hex_e2.Def_dusart_mesh_upper_group216_part03
import Definitions.hex_ff.hex_b6.Def_dusart_mesh_upper_group216_part04
import Definitions.hex_58.hex_40.Def_dusart_mesh_upper_group216_part05
import Definitions.hex_41.hex_e4.Def_dusart_mesh_upper_group216_part06
import Definitions.hex_9b.hex_55.Def_dusart_mesh_upper_group216_part07
import Definitions.hex_32.hex_4b.Def_dusart_mesh_upper_group216_part08
import Definitions.hex_ab.hex_96.Def_dusart_mesh_upper_group216_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g216 : DusartNumeric.GenericSpec 2012602624 2029379840 2012559844707170 2029339248153841 := by
 intro S step compose
 exact (compose (g216_part0 S step @compose) (compose (g216_part1 S step @compose) (compose (g216_part2 S step @compose) (compose (g216_part3 S step @compose) (compose (g216_part4 S step @compose) (compose (g216_part5 S step @compose) (compose (g216_part6 S step @compose) (compose (g216_part7 S step @compose) (compose (g216_part8 S step @compose) (g216_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g216


