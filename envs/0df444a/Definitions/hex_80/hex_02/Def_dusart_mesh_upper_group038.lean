-- Prove2me | Definitions.hex_80.hex_02.Def_dusart_mesh_upper_group038
-- name    : dusart_mesh_upper_group038
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:51:29.514001+00:00
-- url     : https://prove2.me/theorems/800208e1-42a9-4b81-998c-87505c9628d3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ef.hex_61.Def_dusart_mesh_upper_group038_part00
import Definitions.hex_d3.hex_99.Def_dusart_mesh_upper_group038_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g38 : DusartNumeric.GenericSpec 179691776 181788928 179687089529114 181780756083663 := by
 intro S step compose
 exact (compose (g38_part0 S step @compose) (g38_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g38


