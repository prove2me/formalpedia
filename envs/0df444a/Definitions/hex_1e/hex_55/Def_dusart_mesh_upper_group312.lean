-- Prove2me | Definitions.hex_1e.hex_55.Def_dusart_mesh_upper_group312
-- name    : dusart_mesh_upper_group312
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:21:58.583607+00:00
-- url     : https://prove2.me/theorems/1e5536e0-b87d-4243-8b2a-e991c8b053bb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_14.hex_60.Def_dusart_mesh_upper_group312_part00
import Definitions.hex_2c.hex_5d.Def_dusart_mesh_upper_group312_part01
import Definitions.hex_18.hex_12.Def_dusart_mesh_upper_group312_part02
import Definitions.hex_6e.hex_35.Def_dusart_mesh_upper_group312_part03
import Definitions.hex_ff.hex_d5.Def_dusart_mesh_upper_group312_part04
import Definitions.hex_76.hex_fb.Def_dusart_mesh_upper_group312_part05
import Definitions.hex_4c.hex_2e.Def_dusart_mesh_upper_group312_part06
import Definitions.hex_53.hex_44.Def_dusart_mesh_upper_group312_part07
import Definitions.hex_5e.hex_6a.Def_dusart_mesh_upper_group312_part08
import Definitions.hex_9d.hex_26.Def_dusart_mesh_upper_group312_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g312 : DusartNumeric.GenericSpec 3623215360 3639992576 3623158541165671 3639941416348659 := by
 intro S step compose
 exact (compose (g312_part0 S step @compose) (compose (g312_part1 S step @compose) (compose (g312_part2 S step @compose) (compose (g312_part3 S step @compose) (compose (g312_part4 S step @compose) (compose (g312_part5 S step @compose) (compose (g312_part6 S step @compose) (compose (g312_part7 S step @compose) (compose (g312_part8 S step @compose) (g312_part9 S step @compose))))))))))
end DusartFinitePlain


