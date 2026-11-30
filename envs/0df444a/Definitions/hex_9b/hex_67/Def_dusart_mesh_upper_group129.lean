-- Prove2me | Definitions.hex_9b.hex_67.Def_dusart_mesh_upper_group129
-- name    : dusart_mesh_upper_group129
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:56:35.770105+00:00
-- url     : https://prove2.me/theorems/9b679a69-0f87-4761-bac5-f0c16db011a9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_58.hex_a0.Def_dusart_mesh_upper_group129_part00
import Definitions.hex_40.hex_8e.Def_dusart_mesh_upper_group129_part01
import Definitions.hex_83.hex_18.Def_dusart_mesh_upper_group129_part02
import Definitions.hex_3f.hex_58.Def_dusart_mesh_upper_group129_part03
import Definitions.hex_9c.hex_58.Def_dusart_mesh_upper_group129_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g129 : DusartNumeric.GenericSpec 678813952 687202560 678788959008559 687179401977407 := by
 intro S step compose
 exact (compose (g129_part0 S step @compose) (compose (g129_part1 S step @compose) (compose (g129_part2 S step @compose) (compose (g129_part3 S step @compose) (g129_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g129


