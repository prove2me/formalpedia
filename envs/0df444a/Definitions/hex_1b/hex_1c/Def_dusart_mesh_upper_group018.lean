-- Prove2me | Definitions.hex_1b.hex_1c.Def_dusart_mesh_upper_group018
-- name    : dusart_mesh_upper_group018
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:50:46.019766+00:00
-- url     : https://prove2.me/theorems/1b1c355a-9120-4cd4-9558-da5536b3822a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_da.hex_46.Def_dusart_mesh_upper_group018_part00
import Definitions.hex_12.hex_84.Def_dusart_mesh_upper_group018_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g18 : DusartNumeric.GenericSpec 137748736 139845888 137738387741039 139834158377204 := by
 intro S step compose
 exact (compose (g18_part0 S step @compose) (g18_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g18


