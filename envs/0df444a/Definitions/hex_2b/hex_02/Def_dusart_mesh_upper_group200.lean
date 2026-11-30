-- Prove2me | Definitions.hex_2b.hex_02.Def_dusart_mesh_upper_group200
-- name    : dusart_mesh_upper_group200
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:01:43.892599+00:00
-- url     : https://prove2.me/theorems/2b021eb2-96d5-43fb-b056-877a1655d376
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_77.hex_79.Def_dusart_mesh_upper_group200_part00
import Definitions.hex_97.hex_ea.Def_dusart_mesh_upper_group200_part01
import Definitions.hex_52.hex_23.Def_dusart_mesh_upper_group200_part02
import Definitions.hex_57.hex_60.Def_dusart_mesh_upper_group200_part03
import Definitions.hex_22.hex_1f.Def_dusart_mesh_upper_group200_part04
import Definitions.hex_eb.hex_e4.Def_dusart_mesh_upper_group200_part05
import Definitions.hex_a5.hex_20.Def_dusart_mesh_upper_group200_part06
import Definitions.hex_b5.hex_af.Def_dusart_mesh_upper_group200_part07
import Definitions.hex_23.hex_90.Def_dusart_mesh_upper_group200_part08
import Definitions.hex_c6.hex_ff.Def_dusart_mesh_upper_group200_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g200 : DusartNumeric.GenericSpec 1744167168 1760944384 1744130242829047 1760909451249530 := by
 intro S step compose
 exact (compose (g200_part0 S step @compose) (compose (g200_part1 S step @compose) (compose (g200_part2 S step @compose) (compose (g200_part3 S step @compose) (compose (g200_part4 S step @compose) (compose (g200_part5 S step @compose) (compose (g200_part6 S step @compose) (compose (g200_part7 S step @compose) (compose (g200_part8 S step @compose) (g200_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g200


