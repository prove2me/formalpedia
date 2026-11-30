-- Prove2me | Definitions.hex_cd.hex_de.Def_dusart_mesh_upper_group046
-- name    : dusart_mesh_upper_group046
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:50:57.820833+00:00
-- url     : https://prove2.me/theorems/cdde34ad-7de5-4f30-a349-45ed3e0835e8
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3f.hex_10.Def_dusart_mesh_upper_group046_part00
import Definitions.hex_3a.hex_b8.Def_dusart_mesh_upper_group046_part01
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g46 : DusartNumeric.GenericSpec 196468992 198566144 196457178272840 198551126942950 := by
 intro S step compose
 exact (compose (g46_part0 S step @compose) (g46_part1 S step @compose))
end DusartFinitePlain
#print axioms DusartFinitePlain.g46


