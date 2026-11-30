-- Prove2me | Definitions.hex_e7.hex_2c.Def_dusart_mesh_upper_group554
-- name    : dusart_mesh_upper_group554
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:25.754559+00:00
-- url     : https://prove2.me/theorems/e72c04a7-2d1d-4382-b720-9d59bb146542
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a3.hex_51.Def_dusart_mesh_upper_group554_part00
import Definitions.hex_b1.hex_6d.Def_dusart_mesh_upper_group554_part01
import Definitions.hex_f6.hex_17.Def_dusart_mesh_upper_group554_part02
import Definitions.hex_82.hex_50.Def_dusart_mesh_upper_group554_part03
import Definitions.hex_97.hex_a5.Def_dusart_mesh_upper_group554_part04
import Definitions.hex_c0.hex_d4.Def_dusart_mesh_upper_group554_part05
import Definitions.hex_89.hex_5d.Def_dusart_mesh_upper_group554_part06
import Definitions.hex_9d.hex_0d.Def_dusart_mesh_upper_group554_part07
import Definitions.hex_1e.hex_72.Def_dusart_mesh_upper_group554_part08
import Definitions.hex_23.hex_d1.Def_dusart_mesh_upper_group554_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g554 : DusartNumeric.GenericSpec 7683301632 7700078848 7683172399727344 7699952748146596 := by
 intro S step compose
 exact (compose (g554_part0 S step @compose) (compose (g554_part1 S step @compose) (compose (g554_part2 S step @compose) (compose (g554_part3 S step @compose) (compose (g554_part4 S step @compose) (compose (g554_part5 S step @compose) (compose (g554_part6 S step @compose) (compose (g554_part7 S step @compose) (compose (g554_part8 S step @compose) (g554_part9 S step @compose))))))))))
end DusartFinitePlain


