-- Prove2me | Definitions.hex_1f.hex_fd.Def_dusart_mesh_upper_group032
-- name    : dusart_mesh_upper_group032
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:50:38.862019+00:00
-- url     : https://prove2.me/theorems/1ffd9081-d9de-4720-bf6f-e926e2e399a2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_37.hex_12.Def_dusart_mesh_upper_group032_part00
import Definitions.hex_eb.hex_be.Def_dusart_mesh_upper_group032_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g32 : DusartNumeric.GenericSpec 167108864 169206016 167094547216418 169193166247805 := by
 intro S step compose
 exact (compose (g32_part0 S step @compose) (g32_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g32


