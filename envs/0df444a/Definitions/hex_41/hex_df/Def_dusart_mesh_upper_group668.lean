-- Prove2me | Definitions.hex_41.hex_df.Def_dusart_mesh_upper_group668
-- name    : dusart_mesh_upper_group668
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:14:53.765018+00:00
-- url     : https://prove2.me/theorems/41df694f-da96-42d8-be97-89e26e3aca34
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b7.hex_a9.Def_dusart_mesh_upper_group668_part00
import Definitions.hex_23.hex_92.Def_dusart_mesh_upper_group668_part01
import Definitions.hex_fb.hex_a5.Def_dusart_mesh_upper_group668_part02
import Definitions.hex_2c.hex_69.Def_dusart_mesh_upper_group668_part03
import Definitions.hex_83.hex_ac.Def_dusart_mesh_upper_group668_part04
import Definitions.hex_9a.hex_77.Def_dusart_mesh_upper_group668_part05
import Definitions.hex_4a.hex_b0.Def_dusart_mesh_upper_group668_part06
import Definitions.hex_3b.hex_48.Def_dusart_mesh_upper_group668_part07
import Definitions.hex_3f.hex_be.Def_dusart_mesh_upper_group668_part08
import Definitions.hex_93.hex_89.Def_dusart_mesh_upper_group668_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g668 : DusartNumeric.GenericSpec 9595904256 9612681472 9595810911531418 9612594523410731 := by
 intro S step compose
 exact (compose (g668_part0 S step @compose) (compose (g668_part1 S step @compose) (compose (g668_part2 S step @compose) (compose (g668_part3 S step @compose) (compose (g668_part4 S step @compose) (compose (g668_part5 S step @compose) (compose (g668_part6 S step @compose) (compose (g668_part7 S step @compose) (compose (g668_part8 S step @compose) (g668_part9 S step @compose))))))))))
end DusartFinitePlain


