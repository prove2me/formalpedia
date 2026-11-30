-- Prove2me | Definitions.hex_60.hex_55.Def_dusart_mesh_upper_group112
-- name    : dusart_mesh_upper_group112
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:54:11.786362+00:00
-- url     : https://prove2.me/theorems/6055102e-40da-4e28-877f-a0cd0e3feebc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_15.hex_86.Def_dusart_mesh_upper_group112_part00
import Definitions.hex_c9.hex_48.Def_dusart_mesh_upper_group112_part01
import Definitions.hex_97.hex_b8.Def_dusart_mesh_upper_group112_part02
import Definitions.hex_f8.hex_b1.Def_dusart_mesh_upper_group112_part03
import Definitions.hex_e2.hex_56.Def_dusart_mesh_upper_group112_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g112 : DusartNumeric.GenericSpec 536207616 544596224 536181549944858 544563465880650 := by
 intro S step compose
 exact (compose (g112_part0 S step @compose) (compose (g112_part1 S step @compose) (compose (g112_part2 S step @compose) (compose (g112_part3 S step @compose) (g112_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g112


