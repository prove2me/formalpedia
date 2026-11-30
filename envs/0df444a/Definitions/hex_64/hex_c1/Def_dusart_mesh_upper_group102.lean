-- Prove2me | Definitions.hex_64.hex_c1.Def_dusart_mesh_upper_group102
-- name    : dusart_mesh_upper_group102
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:54:57.364926+00:00
-- url     : https://prove2.me/theorems/64c1357b-16b8-4e93-878a-399abdeabaac
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0e.hex_47.Def_dusart_mesh_upper_group102_part00
import Definitions.hex_25.hex_3e.Def_dusart_mesh_upper_group102_part01
import Definitions.hex_52.hex_18.Def_dusart_mesh_upper_group102_part02
import Definitions.hex_00.hex_9a.Def_dusart_mesh_upper_group102_part03
import Definitions.hex_94.hex_a8.Def_dusart_mesh_upper_group102_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g102 : DusartNumeric.GenericSpec 452321536 460710144 452304594241221 460691603070200 := by
 intro S step compose
 exact (compose (g102_part0 S step @compose) (compose (g102_part1 S step @compose) (compose (g102_part2 S step @compose) (compose (g102_part3 S step @compose) (g102_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g102


