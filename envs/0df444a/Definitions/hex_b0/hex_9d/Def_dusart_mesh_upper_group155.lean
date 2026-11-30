-- Prove2me | Definitions.hex_b0.hex_9d.Def_dusart_mesh_upper_group155
-- name    : dusart_mesh_upper_group155
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:02.312876+00:00
-- url     : https://prove2.me/theorems/b09d6536-0a5f-4234-971c-f8763db4a4b5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c0.hex_c3.Def_dusart_mesh_upper_group155_part00
import Definitions.hex_84.hex_bf.Def_dusart_mesh_upper_group155_part01
import Definitions.hex_53.hex_27.Def_dusart_mesh_upper_group155_part02
import Definitions.hex_d9.hex_a4.Def_dusart_mesh_upper_group155_part03
import Definitions.hex_30.hex_c3.Def_dusart_mesh_upper_group155_part04
import Definitions.hex_ba.hex_24.Def_dusart_mesh_upper_group155_part05
import Definitions.hex_fa.hex_1b.Def_dusart_mesh_upper_group155_part06
import Definitions.hex_97.hex_2e.Def_dusart_mesh_upper_group155_part07
import Definitions.hex_41.hex_81.Def_dusart_mesh_upper_group155_part08
import Definitions.hex_e3.hex_1a.Def_dusart_mesh_upper_group155_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g155 : DusartNumeric.GenericSpec 989192448 1005969664 989162585972800 1005945207631586 := by
 intro S step compose
 exact (compose (g155_part0 S step @compose) (compose (g155_part1 S step @compose) (compose (g155_part2 S step @compose) (compose (g155_part3 S step @compose) (compose (g155_part4 S step @compose) (compose (g155_part5 S step @compose) (compose (g155_part6 S step @compose) (compose (g155_part7 S step @compose) (compose (g155_part8 S step @compose) (g155_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g155


