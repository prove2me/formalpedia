-- Prove2me | Definitions.hex_b2.hex_c8.Def_dusart_mesh_upper_group545
-- name    : dusart_mesh_upper_group545
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:18.944287+00:00
-- url     : https://prove2.me/theorems/b2c82ca7-ba1f-4d7b-a63f-b0d8a3aacac7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_08.hex_26.Def_dusart_mesh_upper_group545_part00
import Definitions.hex_73.hex_60.Def_dusart_mesh_upper_group545_part01
import Definitions.hex_cc.hex_bd.Def_dusart_mesh_upper_group545_part02
import Definitions.hex_04.hex_ac.Def_dusart_mesh_upper_group545_part03
import Definitions.hex_a0.hex_10.Def_dusart_mesh_upper_group545_part04
import Definitions.hex_aa.hex_f5.Def_dusart_mesh_upper_group545_part05
import Definitions.hex_8c.hex_88.Def_dusart_mesh_upper_group545_part06
import Definitions.hex_51.hex_3d.Def_dusart_mesh_upper_group545_part07
import Definitions.hex_71.hex_29.Def_dusart_mesh_upper_group545_part08
import Definitions.hex_63.hex_a6.Def_dusart_mesh_upper_group545_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g545 : DusartNumeric.GenericSpec 7532306688 7549083904 7532230318160017 7548993868274872 := by
 intro S step compose
 exact (compose (g545_part0 S step @compose) (compose (g545_part1 S step @compose) (compose (g545_part2 S step @compose) (compose (g545_part3 S step @compose) (compose (g545_part4 S step @compose) (compose (g545_part5 S step @compose) (compose (g545_part6 S step @compose) (compose (g545_part7 S step @compose) (compose (g545_part8 S step @compose) (g545_part9 S step @compose))))))))))
end DusartFinitePlain


