-- Prove2me | Definitions.hex_35.hex_ff.Def_dusart_mesh_upper_group437
-- name    : dusart_mesh_upper_group437
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:45.445159+00:00
-- url     : https://prove2.me/theorems/35fffd66-534c-4f70-ba7c-f5261aa7845e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b9.hex_59.Def_dusart_mesh_upper_group437_part00
import Definitions.hex_c9.hex_36.Def_dusart_mesh_upper_group437_part01
import Definitions.hex_67.hex_e3.Def_dusart_mesh_upper_group437_part02
import Definitions.hex_3f.hex_12.Def_dusart_mesh_upper_group437_part03
import Definitions.hex_96.hex_98.Def_dusart_mesh_upper_group437_part04
import Definitions.hex_e2.hex_f4.Def_dusart_mesh_upper_group437_part05
import Definitions.hex_5b.hex_d8.Def_dusart_mesh_upper_group437_part06
import Definitions.hex_d8.hex_64.Def_dusart_mesh_upper_group437_part07
import Definitions.hex_5e.hex_7b.Def_dusart_mesh_upper_group437_part08
import Definitions.hex_16.hex_d9.Def_dusart_mesh_upper_group437_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g437 : DusartNumeric.GenericSpec 5720367360 5737144576 5720320609363949 5737092967516568 := by
 intro S step compose
 exact (compose (g437_part0 S step @compose) (compose (g437_part1 S step @compose) (compose (g437_part2 S step @compose) (compose (g437_part3 S step @compose) (compose (g437_part4 S step @compose) (compose (g437_part5 S step @compose) (compose (g437_part6 S step @compose) (compose (g437_part7 S step @compose) (compose (g437_part8 S step @compose) (g437_part9 S step @compose))))))))))
end DusartFinitePlain


