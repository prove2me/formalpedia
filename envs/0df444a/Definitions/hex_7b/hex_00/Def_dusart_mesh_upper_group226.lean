-- Prove2me | Definitions.hex_7b.hex_00.Def_dusart_mesh_upper_group226
-- name    : dusart_mesh_upper_group226
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:04:17.809839+00:00
-- url     : https://prove2.me/theorems/7b00953d-1fa0-44e7-88db-bf1240531467
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4a.hex_4b.Def_dusart_mesh_upper_group226_part00
import Definitions.hex_0b.hex_c5.Def_dusart_mesh_upper_group226_part01
import Definitions.hex_19.hex_b6.Def_dusart_mesh_upper_group226_part02
import Definitions.hex_95.hex_0a.Def_dusart_mesh_upper_group226_part03
import Definitions.hex_26.hex_61.Def_dusart_mesh_upper_group226_part04
import Definitions.hex_10.hex_20.Def_dusart_mesh_upper_group226_part05
import Definitions.hex_24.hex_c6.Def_dusart_mesh_upper_group226_part06
import Definitions.hex_a5.hex_21.Def_dusart_mesh_upper_group226_part07
import Definitions.hex_58.hex_2f.Def_dusart_mesh_upper_group226_part08
import Definitions.hex_5a.hex_61.Def_dusart_mesh_upper_group226_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g226 : DusartNumeric.GenericSpec 2180374784 2197152000 2180335408068253 2197108016759433 := by
 intro S step compose
 exact (compose (g226_part0 S step @compose) (compose (g226_part1 S step @compose) (compose (g226_part2 S step @compose) (compose (g226_part3 S step @compose) (compose (g226_part4 S step @compose) (compose (g226_part5 S step @compose) (compose (g226_part6 S step @compose) (compose (g226_part7 S step @compose) (compose (g226_part8 S step @compose) (g226_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g226


