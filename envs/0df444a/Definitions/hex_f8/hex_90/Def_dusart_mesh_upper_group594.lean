-- Prove2me | Definitions.hex_f8.hex_90.Def_dusart_mesh_upper_group594
-- name    : dusart_mesh_upper_group594
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:20.672632+00:00
-- url     : https://prove2.me/theorems/f890d813-b7f1-4910-a4f3-29c68dd2a56f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_37.hex_39.Def_dusart_mesh_upper_group594_part00
import Definitions.hex_f0.hex_4a.Def_dusart_mesh_upper_group594_part01
import Definitions.hex_21.hex_1e.Def_dusart_mesh_upper_group594_part02
import Definitions.hex_54.hex_e5.Def_dusart_mesh_upper_group594_part03
import Definitions.hex_ba.hex_d7.Def_dusart_mesh_upper_group594_part04
import Definitions.hex_1e.hex_a6.Def_dusart_mesh_upper_group594_part05
import Definitions.hex_bf.hex_89.Def_dusart_mesh_upper_group594_part06
import Definitions.hex_06.hex_04.Def_dusart_mesh_upper_group594_part07
import Definitions.hex_31.hex_bf.Def_dusart_mesh_upper_group594_part08
import Definitions.hex_56.hex_b2.Def_dusart_mesh_upper_group594_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g594 : DusartNumeric.GenericSpec 8354390272 8371167488 8354319595350699 8371109470543241 := by
 intro S step compose
 exact (compose (g594_part0 S step @compose) (compose (g594_part1 S step @compose) (compose (g594_part2 S step @compose) (compose (g594_part3 S step @compose) (compose (g594_part4 S step @compose) (compose (g594_part5 S step @compose) (compose (g594_part6 S step @compose) (compose (g594_part7 S step @compose) (compose (g594_part8 S step @compose) (g594_part9 S step @compose))))))))))
end DusartFinitePlain


