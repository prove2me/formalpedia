-- Prove2me | Definitions.hex_ad.hex_12.Def_dusart_mesh_upper_group618
-- name    : dusart_mesh_upper_group618
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:36.126415+00:00
-- url     : https://prove2.me/theorems/ad128f50-95a0-477f-be6b-f4f513bc8560
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b9.hex_94.Def_dusart_mesh_upper_group618_part00
import Definitions.hex_06.hex_89.Def_dusart_mesh_upper_group618_part01
import Definitions.hex_20.hex_46.Def_dusart_mesh_upper_group618_part02
import Definitions.hex_8e.hex_44.Def_dusart_mesh_upper_group618_part03
import Definitions.hex_6d.hex_04.Def_dusart_mesh_upper_group618_part04
import Definitions.hex_64.hex_f9.Def_dusart_mesh_upper_group618_part05
import Definitions.hex_08.hex_bc.Def_dusart_mesh_upper_group618_part06
import Definitions.hex_0c.hex_2d.Def_dusart_mesh_upper_group618_part07
import Definitions.hex_39.hex_ca.Def_dusart_mesh_upper_group618_part08
import Definitions.hex_48.hex_b0.Def_dusart_mesh_upper_group618_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g618 : DusartNumeric.GenericSpec 8757043456 8773820672 8756960169768963 8773726521826864 := by
 intro S step compose
 exact (compose (g618_part0 S step @compose) (compose (g618_part1 S step @compose) (compose (g618_part2 S step @compose) (compose (g618_part3 S step @compose) (compose (g618_part4 S step @compose) (compose (g618_part5 S step @compose) (compose (g618_part6 S step @compose) (compose (g618_part7 S step @compose) (compose (g618_part8 S step @compose) (g618_part9 S step @compose))))))))))
end DusartFinitePlain


