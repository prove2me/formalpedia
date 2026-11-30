-- Prove2me | Definitions.hex_ee.hex_e2.Def_dusart_mesh_upper_group033
-- name    : dusart_mesh_upper_group033
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:50:45.573062+00:00
-- url     : https://prove2.me/theorems/eee27f30-4d83-45da-b983-d4ecc6f11df9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_76.hex_6e.Def_dusart_mesh_upper_group033_part00
import Definitions.hex_3f.hex_a4.Def_dusart_mesh_upper_group033_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g33 : DusartNumeric.GenericSpec 169206016 171303168 169193166247805 171294504430849 := by
 intro S step compose
 exact (compose (g33_part0 S step @compose) (g33_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g33


