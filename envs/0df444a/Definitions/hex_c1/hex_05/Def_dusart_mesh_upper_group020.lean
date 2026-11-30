-- Prove2me | Definitions.hex_c1.hex_05.Def_dusart_mesh_upper_group020
-- name    : dusart_mesh_upper_group020
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:51:20.237803+00:00
-- url     : https://prove2.me/theorems/c1050225-1cff-442d-a93e-5b141c9ec5d0
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9d.hex_39.Def_dusart_mesh_upper_group020_part00
import Definitions.hex_7f.hex_90.Def_dusart_mesh_upper_group020_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g20 : DusartNumeric.GenericSpec 141943040 144040192 141928752422099 144031811556532 := by
 intro S step compose
 exact (compose (g20_part0 S step @compose) (g20_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g20


