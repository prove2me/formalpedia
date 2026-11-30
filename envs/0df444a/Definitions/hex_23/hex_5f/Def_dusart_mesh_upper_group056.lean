-- Prove2me | Definitions.hex_23.hex_5f.Def_dusart_mesh_upper_group056
-- name    : dusart_mesh_upper_group056
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:51:54.941811+00:00
-- url     : https://prove2.me/theorems/235fde85-6b3e-4b65-a58d-dd2154d83325
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1f.hex_ab.Def_dusart_mesh_upper_group056_part00
import Definitions.hex_68.hex_ef.Def_dusart_mesh_upper_group056_part01
import Definitions.hex_17.hex_6e.Def_dusart_mesh_upper_group056_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g56 : DusartNumeric.GenericSpec 234217728 238412032 234197530971831 238400570893257 := by
 intro S step compose
 exact (compose (g56_part0 S step @compose) (compose (g56_part1 S step @compose) (g56_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g56


