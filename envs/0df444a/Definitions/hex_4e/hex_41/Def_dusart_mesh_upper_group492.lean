-- Prove2me | Definitions.hex_4e.hex_41.Def_dusart_mesh_upper_group492
-- name    : dusart_mesh_upper_group492
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:53:35.035172+00:00
-- url     : https://prove2.me/theorems/4e417758-3d26-4693-837e-ee04f2896970
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_51.hex_38.Def_dusart_mesh_upper_group492_part00
import Definitions.hex_29.hex_75.Def_dusart_mesh_upper_group492_part01
import Definitions.hex_5c.hex_98.Def_dusart_mesh_upper_group492_part02
import Definitions.hex_12.hex_90.Def_dusart_mesh_upper_group492_part03
import Definitions.hex_5c.hex_3f.Def_dusart_mesh_upper_group492_part04
import Definitions.hex_aa.hex_f5.Def_dusart_mesh_upper_group492_part05
import Definitions.hex_1b.hex_5b.Def_dusart_mesh_upper_group492_part06
import Definitions.hex_fe.hex_b3.Def_dusart_mesh_upper_group492_part07
import Definitions.hex_c0.hex_3b.Def_dusart_mesh_upper_group492_part08
import Definitions.hex_ca.hex_1b.Def_dusart_mesh_upper_group492_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g492 : DusartNumeric.GenericSpec 6643114240 6659891456 6643063840907749 6659837100005641 := by
 intro S step compose
 exact (compose (g492_part0 S step @compose) (compose (g492_part1 S step @compose) (compose (g492_part2 S step @compose) (compose (g492_part3 S step @compose) (compose (g492_part4 S step @compose) (compose (g492_part5 S step @compose) (compose (g492_part6 S step @compose) (compose (g492_part7 S step @compose) (compose (g492_part8 S step @compose) (g492_part9 S step @compose))))))))))
end DusartFinitePlain


