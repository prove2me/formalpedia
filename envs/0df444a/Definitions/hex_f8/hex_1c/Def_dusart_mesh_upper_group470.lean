-- Prove2me | Definitions.hex_f8.hex_1c.Def_dusart_mesh_upper_group470
-- name    : dusart_mesh_upper_group470
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:32.883467+00:00
-- url     : https://prove2.me/theorems/f81c6fb7-e44a-40b3-901c-6492d434b6ca
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ff.hex_22.Def_dusart_mesh_upper_group470_part00
import Definitions.hex_07.hex_f3.Def_dusart_mesh_upper_group470_part01
import Definitions.hex_e0.hex_0f.Def_dusart_mesh_upper_group470_part02
import Definitions.hex_1a.hex_7f.Def_dusart_mesh_upper_group470_part03
import Definitions.hex_36.hex_46.Def_dusart_mesh_upper_group470_part04
import Definitions.hex_c2.hex_89.Def_dusart_mesh_upper_group470_part05
import Definitions.hex_14.hex_5b.Def_dusart_mesh_upper_group470_part06
import Definitions.hex_6a.hex_f3.Def_dusart_mesh_upper_group470_part07
import Definitions.hex_8a.hex_93.Def_dusart_mesh_upper_group470_part08
import Definitions.hex_14.hex_03.Def_dusart_mesh_upper_group470_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g470 : DusartNumeric.GenericSpec 6274015488 6290792704 6273956230527808 6290748202129363 := by
 intro S step compose
 exact (compose (g470_part0 S step @compose) (compose (g470_part1 S step @compose) (compose (g470_part2 S step @compose) (compose (g470_part3 S step @compose) (compose (g470_part4 S step @compose) (compose (g470_part5 S step @compose) (compose (g470_part6 S step @compose) (compose (g470_part7 S step @compose) (compose (g470_part8 S step @compose) (g470_part9 S step @compose))))))))))
end DusartFinitePlain


