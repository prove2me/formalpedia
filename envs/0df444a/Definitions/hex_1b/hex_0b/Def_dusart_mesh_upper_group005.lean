-- Prove2me | Definitions.hex_1b.hex_0b.Def_dusart_mesh_upper_group005
-- name    : dusart_mesh_upper_group005
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:52:30.492274+00:00
-- url     : https://prove2.me/theorems/1b0b04d0-1a11-41f1-8b85-84fca0c05fff
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_15.hex_d6.Def_dusart_mesh_upper_group005_part00
import Definitions.hex_83.hex_7a.Def_dusart_mesh_upper_group005_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g5 : DusartNumeric.GenericSpec 110485760 112582912 110481560614342 112576881613652 := by
 intro S step compose
 exact (compose (g5_part0 S step @compose) (g5_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g5


