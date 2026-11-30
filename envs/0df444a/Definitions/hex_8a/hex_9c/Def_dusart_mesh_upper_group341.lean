-- Prove2me | Definitions.hex_8a.hex_9c.Def_dusart_mesh_upper_group341
-- name    : dusart_mesh_upper_group341
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:30:48.781024+00:00
-- url     : https://prove2.me/theorems/8a9cda72-337d-4ed0-8de3-094ca93a8481
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f5.hex_eb.Def_dusart_mesh_upper_group341_part00
import Definitions.hex_2f.hex_38.Def_dusart_mesh_upper_group341_part01
import Definitions.hex_5b.hex_3e.Def_dusart_mesh_upper_group341_part02
import Definitions.hex_e3.hex_df.Def_dusart_mesh_upper_group341_part03
import Definitions.hex_bd.hex_b9.Def_dusart_mesh_upper_group341_part04
import Definitions.hex_dc.hex_46.Def_dusart_mesh_upper_group341_part05
import Definitions.hex_25.hex_33.Def_dusart_mesh_upper_group341_part06
import Definitions.hex_d2.hex_86.Def_dusart_mesh_upper_group341_part07
import Definitions.hex_70.hex_7c.Def_dusart_mesh_upper_group341_part08
import Definitions.hex_f4.hex_91.Def_dusart_mesh_upper_group341_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g341 : DusartNumeric.GenericSpec 4109754624 4126531840 4109684349184503 4126473882622560 := by
 intro S step compose
 exact (compose (g341_part0 S step @compose) (compose (g341_part1 S step @compose) (compose (g341_part2 S step @compose) (compose (g341_part3 S step @compose) (compose (g341_part4 S step @compose) (compose (g341_part5 S step @compose) (compose (g341_part6 S step @compose) (compose (g341_part7 S step @compose) (compose (g341_part8 S step @compose) (g341_part9 S step @compose))))))))))
end DusartFinitePlain


