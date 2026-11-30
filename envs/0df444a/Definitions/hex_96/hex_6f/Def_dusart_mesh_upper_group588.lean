-- Prove2me | Definitions.hex_96.hex_6f.Def_dusart_mesh_upper_group588
-- name    : dusart_mesh_upper_group588
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:12.302978+00:00
-- url     : https://prove2.me/theorems/966f8de5-a5eb-4e0a-96f9-efa03971df08
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_7f.hex_46.Def_dusart_mesh_upper_group588_part00
import Definitions.hex_5a.hex_95.Def_dusart_mesh_upper_group588_part01
import Definitions.hex_63.hex_4a.Def_dusart_mesh_upper_group588_part02
import Definitions.hex_c7.hex_1b.Def_dusart_mesh_upper_group588_part03
import Definitions.hex_1b.hex_b6.Def_dusart_mesh_upper_group588_part04
import Definitions.hex_f2.hex_a8.Def_dusart_mesh_upper_group588_part05
import Definitions.hex_48.hex_9f.Def_dusart_mesh_upper_group588_part06
import Definitions.hex_52.hex_5f.Def_dusart_mesh_upper_group588_part07
import Definitions.hex_b6.hex_1c.Def_dusart_mesh_upper_group588_part08
import Definitions.hex_b4.hex_45.Def_dusart_mesh_upper_group588_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g588 : DusartNumeric.GenericSpec 8253726976 8270504192 8253653676332146 8270429765431582 := by
 intro S step compose
 exact (compose (g588_part0 S step @compose) (compose (g588_part1 S step @compose) (compose (g588_part2 S step @compose) (compose (g588_part3 S step @compose) (compose (g588_part4 S step @compose) (compose (g588_part5 S step @compose) (compose (g588_part6 S step @compose) (compose (g588_part7 S step @compose) (compose (g588_part8 S step @compose) (g588_part9 S step @compose))))))))))
end DusartFinitePlain


