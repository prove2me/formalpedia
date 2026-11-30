-- Prove2me | Definitions.hex_d7.hex_f8.Def_dusart_mesh_upper_group024
-- name    : dusart_mesh_upper_group024
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:17.796856+00:00
-- url     : https://prove2.me/theorems/d7f8e84f-fe49-43b7-8e63-a71f2e2e3c68
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_93.hex_a3.Def_dusart_mesh_upper_group024_part00
import Definitions.hex_b7.hex_ce.Def_dusart_mesh_upper_group024_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g24 : DusartNumeric.GenericSpec 150331648 152428800 150321997139092 152413076434030 := by
 intro S step compose
 exact (compose (g24_part0 S step @compose) (g24_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g24


