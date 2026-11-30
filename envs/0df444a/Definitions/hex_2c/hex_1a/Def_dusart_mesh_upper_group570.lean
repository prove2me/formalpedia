-- Prove2me | Definitions.hex_2c.hex_1a.Def_dusart_mesh_upper_group570
-- name    : dusart_mesh_upper_group570
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:59:32.839477+00:00
-- url     : https://prove2.me/theorems/2c1a097c-2627-4fbd-b86e-d2788917f58c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c2.hex_c5.Def_dusart_mesh_upper_group570_part00
import Definitions.hex_44.hex_ed.Def_dusart_mesh_upper_group570_part01
import Definitions.hex_4a.hex_82.Def_dusart_mesh_upper_group570_part02
import Definitions.hex_3f.hex_51.Def_dusart_mesh_upper_group570_part03
import Definitions.hex_dd.hex_05.Def_dusart_mesh_upper_group570_part04
import Definitions.hex_e5.hex_f3.Def_dusart_mesh_upper_group570_part05
import Definitions.hex_57.hex_7b.Def_dusart_mesh_upper_group570_part06
import Definitions.hex_21.hex_e8.Def_dusart_mesh_upper_group570_part07
import Definitions.hex_8d.hex_e1.Def_dusart_mesh_upper_group570_part08
import Definitions.hex_17.hex_5f.Def_dusart_mesh_upper_group570_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g570 : DusartNumeric.GenericSpec 7951737088 7968514304 7951624725353376 7968397897912217 := by
 intro S step compose
 exact (compose (g570_part0 S step @compose) (compose (g570_part1 S step @compose) (compose (g570_part2 S step @compose) (compose (g570_part3 S step @compose) (compose (g570_part4 S step @compose) (compose (g570_part5 S step @compose) (compose (g570_part6 S step @compose) (compose (g570_part7 S step @compose) (compose (g570_part8 S step @compose) (g570_part9 S step @compose))))))))))
end DusartFinitePlain


