-- Prove2me | Definitions.hex_52.hex_0f.Def_dusart_mesh_upper_group604
-- name    : dusart_mesh_upper_group604
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:21.959053+00:00
-- url     : https://prove2.me/theorems/520f24cc-2002-4d43-b25e-ec99aba1d193
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_55.hex_cc.Def_dusart_mesh_upper_group604_part00
import Definitions.hex_09.hex_6c.Def_dusart_mesh_upper_group604_part01
import Definitions.hex_39.hex_55.Def_dusart_mesh_upper_group604_part02
import Definitions.hex_d9.hex_f3.Def_dusart_mesh_upper_group604_part03
import Definitions.hex_1d.hex_fb.Def_dusart_mesh_upper_group604_part04
import Definitions.hex_71.hex_cb.Def_dusart_mesh_upper_group604_part05
import Definitions.hex_a3.hex_e6.Def_dusart_mesh_upper_group604_part06
import Definitions.hex_26.hex_90.Def_dusart_mesh_upper_group604_part07
import Definitions.hex_7d.hex_65.Def_dusart_mesh_upper_group604_part08
import Definitions.hex_84.hex_37.Def_dusart_mesh_upper_group604_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g604 : DusartNumeric.GenericSpec 8522162432 8538939648 8522088084394026 8538862874975369 := by
 intro S step compose
 exact (compose (g604_part0 S step @compose) (compose (g604_part1 S step @compose) (compose (g604_part2 S step @compose) (compose (g604_part3 S step @compose) (compose (g604_part4 S step @compose) (compose (g604_part5 S step @compose) (compose (g604_part6 S step @compose) (compose (g604_part7 S step @compose) (compose (g604_part8 S step @compose) (g604_part9 S step @compose))))))))))
end DusartFinitePlain


