-- Prove2me | Definitions.hex_63.hex_3c.Def_dusart_mesh_upper_group510
-- name    : dusart_mesh_upper_group510
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:58.776342+00:00
-- url     : https://prove2.me/theorems/633cc80e-62e3-4e22-ad26-ff25393be774
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_46.hex_76.Def_dusart_mesh_upper_group510_part00
import Definitions.hex_4e.hex_13.Def_dusart_mesh_upper_group510_part01
import Definitions.hex_4c.hex_a5.Def_dusart_mesh_upper_group510_part02
import Definitions.hex_be.hex_96.Def_dusart_mesh_upper_group510_part03
import Definitions.hex_cc.hex_2e.Def_dusart_mesh_upper_group510_part04
import Definitions.hex_2f.hex_a0.Def_dusart_mesh_upper_group510_part05
import Definitions.hex_20.hex_bd.Def_dusart_mesh_upper_group510_part06
import Definitions.hex_0e.hex_be.Def_dusart_mesh_upper_group510_part07
import Definitions.hex_94.hex_f7.Def_dusart_mesh_upper_group510_part08
import Definitions.hex_81.hex_1c.Def_dusart_mesh_upper_group510_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g510 : DusartNumeric.GenericSpec 6945104128 6961881344 6945034817391510 6961794975462764 := by
 intro S step compose
 exact (compose (g510_part0 S step @compose) (compose (g510_part1 S step @compose) (compose (g510_part2 S step @compose) (compose (g510_part3 S step @compose) (compose (g510_part4 S step @compose) (compose (g510_part5 S step @compose) (compose (g510_part6 S step @compose) (compose (g510_part7 S step @compose) (compose (g510_part8 S step @compose) (g510_part9 S step @compose))))))))))
end DusartFinitePlain


