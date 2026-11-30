-- Prove2me | Definitions.hex_fe.hex_06.Def_dusart_mesh_upper_group139
-- name    : dusart_mesh_upper_group139
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:40.707468+00:00
-- url     : https://prove2.me/theorems/fe06e7f3-cf82-4d5b-9c46-6ffeae8cf708
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_94.hex_18.Def_dusart_mesh_upper_group139_part00
import Definitions.hex_57.hex_fb.Def_dusart_mesh_upper_group139_part01
import Definitions.hex_56.hex_f1.Def_dusart_mesh_upper_group139_part02
import Definitions.hex_7e.hex_97.Def_dusart_mesh_upper_group139_part03
import Definitions.hex_c4.hex_de.Def_dusart_mesh_upper_group139_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g139 : DusartNumeric.GenericSpec 762700032 771088640 762668836872636 771053993855944 := by
 intro S step compose
 exact (compose (g139_part0 S step @compose) (compose (g139_part1 S step @compose) (compose (g139_part2 S step @compose) (compose (g139_part3 S step @compose) (g139_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g139


