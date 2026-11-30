-- Prove2me | Definitions.hex_60.hex_02.Def_dusart_mesh_upper_group115
-- name    : dusart_mesh_upper_group115
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:46.407585+00:00
-- url     : https://prove2.me/theorems/60025641-d991-4075-971e-c290cf457512
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c2.hex_a1.Def_dusart_mesh_upper_group115_part00
import Definitions.hex_85.hex_56.Def_dusart_mesh_upper_group115_part01
import Definitions.hex_e9.hex_c2.Def_dusart_mesh_upper_group115_part02
import Definitions.hex_82.hex_15.Def_dusart_mesh_upper_group115_part03
import Definitions.hex_e5.hex_85.Def_dusart_mesh_upper_group115_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g115 : DusartNumeric.GenericSpec 561373440 569762048 561346317415022 569736163618622 := by
 intro S step compose
 exact (compose (g115_part0 S step @compose) (compose (g115_part1 S step @compose) (compose (g115_part2 S step @compose) (compose (g115_part3 S step @compose) (g115_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g115


