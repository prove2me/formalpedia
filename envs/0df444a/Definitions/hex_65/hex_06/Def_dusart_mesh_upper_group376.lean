-- Prove2me | Definitions.hex_65.hex_06.Def_dusart_mesh_upper_group376
-- name    : dusart_mesh_upper_group376
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:37:44.723363+00:00
-- url     : https://prove2.me/theorems/65068bf7-c67f-4d1f-83e4-7aff3824c998
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_60.hex_74.Def_dusart_mesh_upper_group376_part00
import Definitions.hex_93.hex_b7.Def_dusart_mesh_upper_group376_part01
import Definitions.hex_bd.hex_24.Def_dusart_mesh_upper_group376_part02
import Definitions.hex_64.hex_f6.Def_dusart_mesh_upper_group376_part03
import Definitions.hex_3d.hex_91.Def_dusart_mesh_upper_group376_part04
import Definitions.hex_bd.hex_3c.Def_dusart_mesh_upper_group376_part05
import Definitions.hex_56.hex_91.Def_dusart_mesh_upper_group376_part06
import Definitions.hex_d9.hex_44.Def_dusart_mesh_upper_group376_part07
import Definitions.hex_38.hex_ac.Def_dusart_mesh_upper_group376_part08
import Definitions.hex_2f.hex_2f.Def_dusart_mesh_upper_group376_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g376 : DusartNumeric.GenericSpec 4696957184 4713734400 4696904906644585 4713673101388665 := by
 intro S step compose
 exact (compose (g376_part0 S step @compose) (compose (g376_part1 S step @compose) (compose (g376_part2 S step @compose) (compose (g376_part3 S step @compose) (compose (g376_part4 S step @compose) (compose (g376_part5 S step @compose) (compose (g376_part6 S step @compose) (compose (g376_part7 S step @compose) (compose (g376_part8 S step @compose) (g376_part9 S step @compose))))))))))
end DusartFinitePlain


