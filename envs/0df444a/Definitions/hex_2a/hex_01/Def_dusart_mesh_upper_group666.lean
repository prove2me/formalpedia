-- Prove2me | Definitions.hex_2a.hex_01.Def_dusart_mesh_upper_group666
-- name    : dusart_mesh_upper_group666
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:16:20.078193+00:00
-- url     : https://prove2.me/theorems/2a01a096-b3b8-4c3c-9daf-d790a7327126
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2d.hex_81.Def_dusart_mesh_upper_group666_part00
import Definitions.hex_ed.hex_b4.Def_dusart_mesh_upper_group666_part01
import Definitions.hex_64.hex_e6.Def_dusart_mesh_upper_group666_part02
import Definitions.hex_31.hex_9e.Def_dusart_mesh_upper_group666_part03
import Definitions.hex_3b.hex_96.Def_dusart_mesh_upper_group666_part04
import Definitions.hex_76.hex_09.Def_dusart_mesh_upper_group666_part05
import Definitions.hex_5d.hex_a6.Def_dusart_mesh_upper_group666_part06
import Definitions.hex_9a.hex_f4.Def_dusart_mesh_upper_group666_part07
import Definitions.hex_66.hex_04.Def_dusart_mesh_upper_group666_part08
import Definitions.hex_0f.hex_50.Def_dusart_mesh_upper_group666_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g666 : DusartNumeric.GenericSpec 9562349824 9579127040 9562248899246487 9579029449772796 := by
 intro S step compose
 exact (compose (g666_part0 S step @compose) (compose (g666_part1 S step @compose) (compose (g666_part2 S step @compose) (compose (g666_part3 S step @compose) (compose (g666_part4 S step @compose) (compose (g666_part5 S step @compose) (compose (g666_part6 S step @compose) (compose (g666_part7 S step @compose) (compose (g666_part8 S step @compose) (g666_part9 S step @compose))))))))))
end DusartFinitePlain


