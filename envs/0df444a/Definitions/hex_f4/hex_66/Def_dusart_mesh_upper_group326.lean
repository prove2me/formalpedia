-- Prove2me | Definitions.hex_f4.hex_66.Def_dusart_mesh_upper_group326
-- name    : dusart_mesh_upper_group326
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:25:11.415395+00:00
-- url     : https://prove2.me/theorems/f466bb72-c629-4c64-b910-2dc9ad0249a9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_44.hex_cd.Def_dusart_mesh_upper_group326_part00
import Definitions.hex_fb.hex_92.Def_dusart_mesh_upper_group326_part01
import Definitions.hex_b1.hex_53.Def_dusart_mesh_upper_group326_part02
import Definitions.hex_ca.hex_8b.Def_dusart_mesh_upper_group326_part03
import Definitions.hex_64.hex_e6.Def_dusart_mesh_upper_group326_part04
import Definitions.hex_66.hex_fe.Def_dusart_mesh_upper_group326_part05
import Definitions.hex_3e.hex_bf.Def_dusart_mesh_upper_group326_part06
import Definitions.hex_a3.hex_0e.Def_dusart_mesh_upper_group326_part07
import Definitions.hex_62.hex_6a.Def_dusart_mesh_upper_group326_part08
import Definitions.hex_56.hex_44.Def_dusart_mesh_upper_group326_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g326 : DusartNumeric.GenericSpec 3858096384 3874873600 3858049232401039 3874836111319544 := by
 intro S step compose
 exact (compose (g326_part0 S step @compose) (compose (g326_part1 S step @compose) (compose (g326_part2 S step @compose) (compose (g326_part3 S step @compose) (compose (g326_part4 S step @compose) (compose (g326_part5 S step @compose) (compose (g326_part6 S step @compose) (compose (g326_part7 S step @compose) (compose (g326_part8 S step @compose) (g326_part9 S step @compose))))))))))
end DusartFinitePlain


