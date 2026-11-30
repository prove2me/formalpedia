-- Prove2me | Definitions.hex_61.hex_80.Def_dusart_mesh_upper_group458
-- name    : dusart_mesh_upper_group458
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:33.349684+00:00
-- url     : https://prove2.me/theorems/6180d1f5-730b-4020-a85e-c555e703b91c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e4.hex_87.Def_dusart_mesh_upper_group458_part00
import Definitions.hex_d3.hex_ef.Def_dusart_mesh_upper_group458_part01
import Definitions.hex_c8.hex_c4.Def_dusart_mesh_upper_group458_part02
import Definitions.hex_ea.hex_36.Def_dusart_mesh_upper_group458_part03
import Definitions.hex_6a.hex_3b.Def_dusart_mesh_upper_group458_part04
import Definitions.hex_34.hex_1c.Def_dusart_mesh_upper_group458_part05
import Definitions.hex_8c.hex_fd.Def_dusart_mesh_upper_group458_part06
import Definitions.hex_39.hex_3d.Def_dusart_mesh_upper_group458_part07
import Definitions.hex_c9.hex_de.Def_dusart_mesh_upper_group458_part08
import Definitions.hex_62.hex_ba.Def_dusart_mesh_upper_group458_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g458 : DusartNumeric.GenericSpec 6072688896 6089466112 6072613033599204 6089392974397733 := by
 intro S step compose
 exact (compose (g458_part0 S step @compose) (compose (g458_part1 S step @compose) (compose (g458_part2 S step @compose) (compose (g458_part3 S step @compose) (compose (g458_part4 S step @compose) (compose (g458_part5 S step @compose) (compose (g458_part6 S step @compose) (compose (g458_part7 S step @compose) (compose (g458_part8 S step @compose) (g458_part9 S step @compose))))))))))
end DusartFinitePlain


