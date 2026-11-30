-- Prove2me | Definitions.hex_04.hex_ff.Def_dusart_mesh_upper_group647
-- name    : dusart_mesh_upper_group647
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:09:51.045318+00:00
-- url     : https://prove2.me/theorems/04ff4d7b-f6d1-4ad7-b9d2-c4cbfffc1928
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ef.hex_39.Def_dusart_mesh_upper_group647_part00
import Definitions.hex_c0.hex_d6.Def_dusart_mesh_upper_group647_part01
import Definitions.hex_55.hex_8d.Def_dusart_mesh_upper_group647_part02
import Definitions.hex_9c.hex_da.Def_dusart_mesh_upper_group647_part03
import Definitions.hex_06.hex_b2.Def_dusart_mesh_upper_group647_part04
import Definitions.hex_a9.hex_a0.Def_dusart_mesh_upper_group647_part05
import Definitions.hex_fc.hex_f1.Def_dusart_mesh_upper_group647_part06
import Definitions.hex_5c.hex_60.Def_dusart_mesh_upper_group647_part07
import Definitions.hex_89.hex_41.Def_dusart_mesh_upper_group647_part08
import Definitions.hex_03.hex_58.Def_dusart_mesh_upper_group647_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g647 : DusartNumeric.GenericSpec 9243582720 9260359936 9243480414236856 9260257114797993 := by
 intro S step compose
 exact (compose (g647_part0 S step @compose) (compose (g647_part1 S step @compose) (compose (g647_part2 S step @compose) (compose (g647_part3 S step @compose) (compose (g647_part4 S step @compose) (compose (g647_part5 S step @compose) (compose (g647_part6 S step @compose) (compose (g647_part7 S step @compose) (compose (g647_part8 S step @compose) (g647_part9 S step @compose))))))))))
end DusartFinitePlain


