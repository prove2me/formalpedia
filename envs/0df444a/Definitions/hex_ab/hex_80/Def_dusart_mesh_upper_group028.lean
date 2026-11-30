-- Prove2me | Definitions.hex_ab.hex_80.Def_dusart_mesh_upper_group028
-- name    : dusart_mesh_upper_group028
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:51:27.17089+00:00
-- url     : https://prove2.me/theorems/ab8000f0-1d4f-4afb-90df-eeb1718a1602
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e8.hex_7e.Def_dusart_mesh_upper_group028_part00
import Definitions.hex_5a.hex_b1.Def_dusart_mesh_upper_group028_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g28 : DusartNumeric.GenericSpec 158720256 160817408 158704972339413 160804854096877 := by
 intro S step compose
 exact (compose (g28_part0 S step @compose) (g28_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g28


