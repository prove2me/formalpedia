-- Prove2me | Definitions.hex_c4.hex_6f.Def_dusart_mesh_upper_group580
-- name    : dusart_mesh_upper_group580
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:00:40.332991+00:00
-- url     : https://prove2.me/theorems/c46fd22f-596d-4860-b8f5-b2cfb396080b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_7a.hex_b1.Def_dusart_mesh_upper_group580_part00
import Definitions.hex_62.hex_55.Def_dusart_mesh_upper_group580_part01
import Definitions.hex_57.hex_fe.Def_dusart_mesh_upper_group580_part02
import Definitions.hex_84.hex_0a.Def_dusart_mesh_upper_group580_part03
import Definitions.hex_c1.hex_0f.Def_dusart_mesh_upper_group580_part04
import Definitions.hex_a2.hex_a7.Def_dusart_mesh_upper_group580_part05
import Definitions.hex_c2.hex_69.Def_dusart_mesh_upper_group580_part06
import Definitions.hex_22.hex_0a.Def_dusart_mesh_upper_group580_part07
import Definitions.hex_b8.hex_76.Def_dusart_mesh_upper_group580_part08
import Definitions.hex_cc.hex_4c.Def_dusart_mesh_upper_group580_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g580 : DusartNumeric.GenericSpec 8119509248 8136286464 8119422376195915 8136183078121757 := by
 intro S step compose
 exact (compose (g580_part0 S step @compose) (compose (g580_part1 S step @compose) (compose (g580_part2 S step @compose) (compose (g580_part3 S step @compose) (compose (g580_part4 S step @compose) (compose (g580_part5 S step @compose) (compose (g580_part6 S step @compose) (compose (g580_part7 S step @compose) (compose (g580_part8 S step @compose) (g580_part9 S step @compose))))))))))
end DusartFinitePlain


