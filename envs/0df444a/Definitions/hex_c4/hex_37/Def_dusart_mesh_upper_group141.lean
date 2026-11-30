-- Prove2me | Definitions.hex_c4.hex_37.Def_dusart_mesh_upper_group141
-- name    : dusart_mesh_upper_group141
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:10.832404+00:00
-- url     : https://prove2.me/theorems/c4374422-1b0f-4892-a8cf-d99f437d15ce
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e5.hex_54.Def_dusart_mesh_upper_group141_part00
import Definitions.hex_6d.hex_04.Def_dusart_mesh_upper_group141_part01
import Definitions.hex_ab.hex_25.Def_dusart_mesh_upper_group141_part02
import Definitions.hex_68.hex_e9.Def_dusart_mesh_upper_group141_part03
import Definitions.hex_f0.hex_f6.Def_dusart_mesh_upper_group141_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g141 : DusartNumeric.GenericSpec 779477248 787865856 779438530447576 787833926345478 := by
 intro S step compose
 exact (compose (g141_part0 S step @compose) (compose (g141_part1 S step @compose) (compose (g141_part2 S step @compose) (compose (g141_part3 S step @compose) (g141_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g141


