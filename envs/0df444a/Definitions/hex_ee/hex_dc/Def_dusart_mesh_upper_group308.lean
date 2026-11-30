-- Prove2me | Definitions.hex_ee.hex_dc.Def_dusart_mesh_upper_group308
-- name    : dusart_mesh_upper_group308
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:20:44.828741+00:00
-- url     : https://prove2.me/theorems/eedc2866-d69a-4308-aa7b-dd6b43cd0e8d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_29.hex_28.Def_dusart_mesh_upper_group308_part00
import Definitions.hex_ef.hex_b1.Def_dusart_mesh_upper_group308_part01
import Definitions.hex_f4.hex_e1.Def_dusart_mesh_upper_group308_part02
import Definitions.hex_1a.hex_f6.Def_dusart_mesh_upper_group308_part03
import Definitions.hex_a9.hex_28.Def_dusart_mesh_upper_group308_part04
import Definitions.hex_e5.hex_4a.Def_dusart_mesh_upper_group308_part05
import Definitions.hex_21.hex_ee.Def_dusart_mesh_upper_group308_part06
import Definitions.hex_79.hex_31.Def_dusart_mesh_upper_group308_part07
import Definitions.hex_0d.hex_7f.Def_dusart_mesh_upper_group308_part08
import Definitions.hex_f0.hex_f5.Def_dusart_mesh_upper_group308_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g308 : DusartNumeric.GenericSpec 3556106496 3572883712 3556063170995145 3572839810092944 := by
 intro S step compose
 exact (compose (g308_part0 S step @compose) (compose (g308_part1 S step @compose) (compose (g308_part2 S step @compose) (compose (g308_part3 S step @compose) (compose (g308_part4 S step @compose) (compose (g308_part5 S step @compose) (compose (g308_part6 S step @compose) (compose (g308_part7 S step @compose) (compose (g308_part8 S step @compose) (g308_part9 S step @compose))))))))))
end DusartFinitePlain


