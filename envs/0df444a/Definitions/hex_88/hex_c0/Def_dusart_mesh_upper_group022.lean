-- Prove2me | Definitions.hex_88.hex_c0.Def_dusart_mesh_upper_group022
-- name    : dusart_mesh_upper_group022
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:50:53.635338+00:00
-- url     : https://prove2.me/theorems/88c0d496-9f0d-4bd4-a9f2-4f91c106b441
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6c.hex_32.Def_dusart_mesh_upper_group022_part00
import Definitions.hex_93.hex_63.Def_dusart_mesh_upper_group022_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g22 : DusartNumeric.GenericSpec 146137344 148234496 146128928829240 148226029359603 := by
 intro S step compose
 exact (compose (g22_part0 S step @compose) (g22_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g22


