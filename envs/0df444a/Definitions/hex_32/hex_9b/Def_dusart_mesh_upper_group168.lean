-- Prove2me | Definitions.hex_32.hex_9b.Def_dusart_mesh_upper_group168
-- name    : dusart_mesh_upper_group168
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:01.22318+00:00
-- url     : https://prove2.me/theorems/329b66bf-d006-4e48-80a5-d0a1c5fe3f26
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_af.hex_93.Def_dusart_mesh_upper_group168_part00
import Definitions.hex_d7.hex_05.Def_dusart_mesh_upper_group168_part01
import Definitions.hex_3d.hex_4f.Def_dusart_mesh_upper_group168_part02
import Definitions.hex_a3.hex_21.Def_dusart_mesh_upper_group168_part03
import Definitions.hex_69.hex_01.Def_dusart_mesh_upper_group168_part04
import Definitions.hex_eb.hex_ba.Def_dusart_mesh_upper_group168_part05
import Definitions.hex_f8.hex_39.Def_dusart_mesh_upper_group168_part06
import Definitions.hex_26.hex_4b.Def_dusart_mesh_upper_group168_part07
import Definitions.hex_d3.hex_f5.Def_dusart_mesh_upper_group168_part08
import Definitions.hex_d8.hex_5c.Def_dusart_mesh_upper_group168_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g168 : DusartNumeric.GenericSpec 1207296256 1224073472 1207257236479811 1224038429973267 := by
 intro S step compose
 exact (compose (g168_part0 S step @compose) (compose (g168_part1 S step @compose) (compose (g168_part2 S step @compose) (compose (g168_part3 S step @compose) (compose (g168_part4 S step @compose) (compose (g168_part5 S step @compose) (compose (g168_part6 S step @compose) (compose (g168_part7 S step @compose) (compose (g168_part8 S step @compose) (g168_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g168


