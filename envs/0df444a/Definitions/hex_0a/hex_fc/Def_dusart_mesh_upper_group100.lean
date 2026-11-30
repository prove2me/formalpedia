-- Prove2me | Definitions.hex_0a.hex_fc.Def_dusart_mesh_upper_group100
-- name    : dusart_mesh_upper_group100
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:59.587423+00:00
-- url     : https://prove2.me/theorems/0afc9a90-aff0-461c-91a0-b2398ad3f295
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d4.hex_04.Def_dusart_mesh_upper_group100_part00
import Definitions.hex_fd.hex_85.Def_dusart_mesh_upper_group100_part01
import Definitions.hex_65.hex_ed.Def_dusart_mesh_upper_group100_part02
import Definitions.hex_e9.hex_02.Def_dusart_mesh_upper_group100_part03
import Definitions.hex_ce.hex_b8.Def_dusart_mesh_upper_group100_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g100 : DusartNumeric.GenericSpec 435544320 443932928 435523149688470 443916799798832 := by
 intro S step compose
 exact (compose (g100_part0 S step @compose) (compose (g100_part1 S step @compose) (compose (g100_part2 S step @compose) (compose (g100_part3 S step @compose) (g100_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g100


