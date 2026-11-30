-- Prove2me | Definitions.hex_f3.hex_53.Def_dusart_mesh_upper_group011
-- name    : dusart_mesh_upper_group011
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:51:39.45893+00:00
-- url     : https://prove2.me/theorems/f353992a-1184-4099-bc63-03a80f59aefc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ca.hex_f3.Def_dusart_mesh_upper_group011_part00
import Definitions.hex_c2.hex_f2.Def_dusart_mesh_upper_group011_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g11 : DusartNumeric.GenericSpec 123068672 125165824 123054220862937 125154023843809 := by
 intro S step compose
 exact (compose (g11_part0 S step @compose) (g11_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g11


