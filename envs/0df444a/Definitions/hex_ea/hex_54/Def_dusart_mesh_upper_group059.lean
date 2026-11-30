-- Prove2me | Definitions.hex_ea.hex_54.Def_dusart_mesh_upper_group059
-- name    : dusart_mesh_upper_group059
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:52:14.600328+00:00
-- url     : https://prove2.me/theorems/ea54bfd6-fc57-4f34-b6a7-e44a0f8f94a7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_fe.hex_76.Def_dusart_mesh_upper_group059_part00
import Definitions.hex_49.hex_6f.Def_dusart_mesh_upper_group059_part01
import Definitions.hex_3e.hex_e9.Def_dusart_mesh_upper_group059_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g59 : DusartNumeric.GenericSpec 246800640 250994944 246788180458025 250983698620595 := by
 intro S step compose
 exact (compose (g59_part0 S step @compose) (compose (g59_part1 S step @compose) (g59_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g59


