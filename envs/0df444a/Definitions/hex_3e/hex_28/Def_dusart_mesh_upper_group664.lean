-- Prove2me | Definitions.hex_3e.hex_28.Def_dusart_mesh_upper_group664
-- name    : dusart_mesh_upper_group664
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:13:49.702871+00:00
-- url     : https://prove2.me/theorems/3e28f04c-9bbb-4e1b-ac99-fb6c8ca897cc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_33.hex_d2.Def_dusart_mesh_upper_group664_part00
import Definitions.hex_cb.hex_01.Def_dusart_mesh_upper_group664_part01
import Definitions.hex_40.hex_2f.Def_dusart_mesh_upper_group664_part02
import Definitions.hex_98.hex_d4.Def_dusart_mesh_upper_group664_part03
import Definitions.hex_bb.hex_92.Def_dusart_mesh_upper_group664_part04
import Definitions.hex_b6.hex_0c.Def_dusart_mesh_upper_group664_part05
import Definitions.hex_8d.hex_92.Def_dusart_mesh_upper_group664_part06
import Definitions.hex_cb.hex_77.Def_dusart_mesh_upper_group664_part07
import Definitions.hex_9f.hex_23.Def_dusart_mesh_upper_group664_part08
import Definitions.hex_5a.hex_1d.Def_dusart_mesh_upper_group664_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g664 : DusartNumeric.GenericSpec 9528795392 9545572608 9528702328632904 9545474271302836 := by
 intro S step compose
 exact (compose (g664_part0 S step @compose) (compose (g664_part1 S step @compose) (compose (g664_part2 S step @compose) (compose (g664_part3 S step @compose) (compose (g664_part4 S step @compose) (compose (g664_part5 S step @compose) (compose (g664_part6 S step @compose) (compose (g664_part7 S step @compose) (compose (g664_part8 S step @compose) (g664_part9 S step @compose))))))))))
end DusartFinitePlain


