-- Prove2me | Definitions.hex_4f.hex_93.Def_dusart_mesh_upper_group222
-- name    : dusart_mesh_upper_group222
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:34.567975+00:00
-- url     : https://prove2.me/theorems/4f932b51-7c7a-4ee7-be92-e9ca5ebb4c53
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_cd.hex_b1.Def_dusart_mesh_upper_group222_part00
import Definitions.hex_f7.hex_21.Def_dusart_mesh_upper_group222_part01
import Definitions.hex_55.hex_f6.Def_dusart_mesh_upper_group222_part02
import Definitions.hex_d2.hex_cf.Def_dusart_mesh_upper_group222_part03
import Definitions.hex_0f.hex_8b.Def_dusart_mesh_upper_group222_part04
import Definitions.hex_98.hex_db.Def_dusart_mesh_upper_group222_part05
import Definitions.hex_a2.hex_4d.Def_dusart_mesh_upper_group222_part06
import Definitions.hex_77.hex_fc.Def_dusart_mesh_upper_group222_part07
import Definitions.hex_b5.hex_77.Def_dusart_mesh_upper_group222_part08
import Definitions.hex_59.hex_af.Def_dusart_mesh_upper_group222_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g222 : DusartNumeric.GenericSpec 2113265920 2130043136 2113235110363146 2129999298941350 := by
 intro S step compose
 exact (compose (g222_part0 S step @compose) (compose (g222_part1 S step @compose) (compose (g222_part2 S step @compose) (compose (g222_part3 S step @compose) (compose (g222_part4 S step @compose) (compose (g222_part5 S step @compose) (compose (g222_part6 S step @compose) (compose (g222_part7 S step @compose) (compose (g222_part8 S step @compose) (g222_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g222


