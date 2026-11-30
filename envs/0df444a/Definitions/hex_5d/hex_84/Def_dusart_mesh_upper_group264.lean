-- Prove2me | Definitions.hex_5d.hex_84.Def_dusart_mesh_upper_group264
-- name    : dusart_mesh_upper_group264
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:04:30.015217+00:00
-- url     : https://prove2.me/theorems/5d849b9c-7c32-4043-89dc-2f1c7bb920a7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_03.hex_3a.Def_dusart_mesh_upper_group264_part00
import Definitions.hex_e4.hex_f7.Def_dusart_mesh_upper_group264_part01
import Definitions.hex_ca.hex_56.Def_dusart_mesh_upper_group264_part02
import Definitions.hex_78.hex_55.Def_dusart_mesh_upper_group264_part03
import Definitions.hex_63.hex_f3.Def_dusart_mesh_upper_group264_part04
import Definitions.hex_96.hex_2c.Def_dusart_mesh_upper_group264_part05
import Definitions.hex_72.hex_24.Def_dusart_mesh_upper_group264_part06
import Definitions.hex_18.hex_c0.Def_dusart_mesh_upper_group264_part07
import Definitions.hex_10.hex_47.Def_dusart_mesh_upper_group264_part08
import Definitions.hex_db.hex_b3.Def_dusart_mesh_upper_group264_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g264 : DusartNumeric.GenericSpec 2817908992 2834686208 2817860004039128 2834641331636288 := by
 intro S step compose
 exact (compose (g264_part0 S step @compose) (compose (g264_part1 S step @compose) (compose (g264_part2 S step @compose) (compose (g264_part3 S step @compose) (compose (g264_part4 S step @compose) (compose (g264_part5 S step @compose) (compose (g264_part6 S step @compose) (compose (g264_part7 S step @compose) (compose (g264_part8 S step @compose) (g264_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g264


