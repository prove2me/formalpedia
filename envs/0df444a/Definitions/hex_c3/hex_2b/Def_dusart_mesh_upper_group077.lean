-- Prove2me | Definitions.hex_c3.hex_2b.Def_dusart_mesh_upper_group077
-- name    : dusart_mesh_upper_group077
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:51:47.21579+00:00
-- url     : https://prove2.me/theorems/c32bb857-a8b6-4bd1-903d-9d6c2f430030
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_86.hex_5d.Def_dusart_mesh_upper_group077_part00
import Definitions.hex_4a.hex_63.Def_dusart_mesh_upper_group077_part01
import Definitions.hex_4f.hex_54.Def_dusart_mesh_upper_group077_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g77 : DusartNumeric.GenericSpec 322298112 326492416 322279318081068 326476142397366 := by
 intro S step compose
 exact (compose (g77_part0 S step @compose) (compose (g77_part1 S step @compose) (g77_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g77


